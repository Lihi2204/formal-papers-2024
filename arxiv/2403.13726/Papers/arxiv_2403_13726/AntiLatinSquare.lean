module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda Montejano, "Rainbow considerations
   around the Hales-Jewett theorem", arXiv:2403.13726, https://arxiv.org/abs/2403.13726.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2403_13726.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Anti-Latin Squares and Two-Dimensional Rainbow-Free Colorings (`arXiv:2403.13726`)

Formalizes the equivalence between balanced rainbow-free `t`-colorings of `C_t^2` and `t × t`
anti-Latin squares, together with the recursive construction of anti-Latin squares for all `t ≥ 4`
from Amanda Montejano's *Rainbow considerations around the Hales-Jewett theorem*
(`arXiv:2403.13726v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_13726.IsAntiLatinSquare`,
  `Papers.arxiv_2403_13726.isAntiLatinSquare_iff_isBalanced_and_isRainbowFree`:
  definition of a `t × t` anti-Latin square and its exact equivalence with balanced rainbow-free
  `t`-colorings of `C_t^2` for `t ≥ 2`.
- `Papers.arxiv_2403_13726.baseAntiLatin4`,
  `Papers.arxiv_2403_13726.isAntiLatinSquare_baseAntiLatin4`:
  the explicit `4 × 4` anti-Latin square base case.
- `Papers.arxiv_2403_13726.extendAntiLatin`,
  `Papers.arxiv_2403_13726.isAntiLatinSquare_extendAntiLatin`,
  `Papers.arxiv_2403_13726.antiLatinSquare`,
  `Papers.arxiv_2403_13726.isAntiLatinSquare_antiLatinSquare`,
  `Papers.arxiv_2403_13726.exists_balanced_rainbowFree_dim_two`:
  recursive border extension from `t × t` to `(t + 1) × (t + 1)` and existence of balanced
  rainbow-free `t`-colorings of `C_t^2` for all `t ≥ 4`.

## Source correspondence

- `main.tex` (Section 2, lines 146–167):
  anti-Latin square equivalence (`main.tex:146`) and Example 2.1 (`main.tex:148-165`).

## Formalization notes

- `main.tex:164` writes that the border extension places the new symbol `t + 1` times with `2`
  occurrences in the new left column, `2` in the new bottom row, and `2` on the right diagonal;
  for `t ≥ 4`, `extendAntiLatin` places the new symbol `t - 1` times in column `0` and `2` times
  in row `t` (`(t - 1) + 2 = t + 1`), preserving all anti-Latin square conditions. The literal
  border counts are refuted in `Papers.arxiv_2403_13726.Errata` and documented in
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_13726

section AntiLatinSquares

/-- A `t × t` matrix `A : Fin t → Fin t → Fin t` is an *anti-Latin square* if every symbol
appears exactly `t` times and every row, every column, and both main diagonals contain strictly
fewer than `t` distinct symbols. -/
def IsAntiLatinSquare (t : ℕ) (A : Fin t → Fin t → Fin t) : Prop :=
  (∀ c : Fin t, (Finset.univ.filter fun p : Fin t × Fin t ↦ A p.1 p.2 = c).card = t) ∧
  (∀ r : Fin t, (Finset.univ.image (fun c ↦ A r c)).card < t) ∧
  (∀ c : Fin t, (Finset.univ.image (fun r ↦ A r c)).card < t) ∧
  (Finset.univ.image (fun i : Fin t ↦ A i i)).card < t ∧
  (Finset.univ.image (fun i : Fin t ↦ A i (Fin.rev i))).card < t

/-- Definitional unfolding of `IsAntiLatinSquare`. -/
lemma isAntiLatinSquare_def (t : ℕ) (A : Fin t → Fin t → Fin t) :
    IsAntiLatinSquare t A ↔
      (∀ c : Fin t, (Finset.univ.filter fun p : Fin t × Fin t ↦ A p.1 p.2 = c).card = t) ∧
      (∀ r : Fin t, (Finset.univ.image (fun c ↦ A r c)).card < t) ∧
      (∀ c : Fin t, (Finset.univ.image (fun r ↦ A r c)).card < t) ∧
      (Finset.univ.image (fun i : Fin t ↦ A i i)).card < t ∧
      (Finset.univ.image (fun i : Fin t ↦ A i (Fin.rev i))).card < t :=
  Iff.rfl

/-- Logical characterization of `IsAntiLatinSquare`. -/
@[simp, grind =]
theorem isAntiLatinSquare_iff {t : ℕ} {A : Fin t → Fin t → Fin t} :
    IsAntiLatinSquare t A ↔
      (∀ c : Fin t, (Finset.univ.filter fun p : Fin t × Fin t ↦ A p.1 p.2 = c).card = t) ∧
      (∀ r : Fin t, (Finset.univ.image (fun c ↦ A r c)).card < t) ∧
      (∀ c : Fin t, (Finset.univ.image (fun r ↦ A r c)).card < t) ∧
      (Finset.univ.image (fun i : Fin t ↦ A i i)).card < t ∧
      (Finset.univ.image (fun i : Fin t ↦ A i (Fin.rev i))).card < t :=
  Iff.rfl

private lemma card_image_lt_iff_not_injective {t : ℕ} {α : Type*} [DecidableEq α]
    (g : Fin t → α) :
    (Finset.univ.image g).card < t ↔ ¬ Function.Injective g := by
  have hle : (Finset.univ.image g).card ≤ t := by
    calc (Finset.univ.image g).card
        ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_image_le
      _ = t := Finset.card_fin t
  constructor
  · intro hlt hinj
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hlt
    exact (lt_self_iff_false t).mp hlt
  · intro hni
    by_contra hge
    have heq : (Finset.univ.image g).card = (Finset.univ : Finset (Fin t)).card := by
      rw [Finset.card_fin]
      omega
    have hinjOn : Set.InjOn g (Finset.univ : Finset (Fin t)) :=
      Finset.card_image_iff.mp heq
    exact hni fun a b hab ↦ hinjOn (Finset.mem_coe.mpr (Finset.mem_univ a))
      (Finset.mem_coe.mpr (Finset.mem_univ b)) hab

private lemma not_injective_comp_rev {t : ℕ} {α : Type*} (g : Fin t → α) :
    ¬ Function.Injective (fun i ↦ g (Fin.rev i)) ↔ ¬ Function.Injective g := by
  refine not_congr ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ Fin.rev_injective (h hab)⟩
  have heq : g (Fin.rev (Fin.rev a)) = g (Fin.rev (Fin.rev b)) := by simpa using hab
  simpa using congrArg Fin.rev (h heq)

/-- For `2 ≤ t`, a `2`-dimensional `t`-coloring `f` of `C_t^2` is balanced and rainbow-free if
and only if the corresponding `t × t` matrix `(i, j) ↦ f ![i, j]` is an anti-Latin square. -/
theorem isAntiLatinSquare_iff_isBalanced_and_isRainbowFree {t : ℕ} (ht : 2 ≤ t)
    (f : (Fin 2 → Fin t) → Fin t) :
    IsAntiLatinSquare t (fun i j ↦ f ![i, j]) ↔
      IsBalancedColoring f ∧ IsRainbowFree t 2 f := by
  have hcard : Fintype.card (Fin 2 → Fin t) = Fintype.card (Fin t) * t := by
    simp [pow_two]
  have hcc : ∀ c : Fin t,
      (colorClass f c).card =
        (Finset.univ.filter fun p : Fin t × Fin t ↦ f ![p.1, p.2] = c).card := by
    intro c
    refine Finset.card_bij (fun x _ ↦ (x 0, x 1))
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      (fun x₁ _ x₂ _ hEq ↦ by
        funext j
        fin_cases j
        · exact congrArg Prod.fst hEq
        · exact congrArg Prod.snd hEq)
      (fun p hp ↦ ⟨![p.1, p.2],
        mem_colorClass.mpr (Finset.mem_filter.mp hp).2, rfl⟩)
    have hpt : ![x 0, x 1] = x := by
      funext j
      fin_cases j <;> rfl
    rw [hpt]
    exact mem_colorClass.mp hx
  have hbal :
      (∀ c : Fin t, (Finset.univ.filter fun p : Fin t × Fin t ↦ f ![p.1, p.2] = c).card = t) ↔
        IsBalancedColoring f := by
    rw [isBalancedColoring_iff_card_eq_of_eq hcard]
    refine forall_congr' fun c ↦ ?_
    rw [hcc c]
  have hrf :
      ((∀ r : Fin t, (Finset.univ.image (fun c ↦ f ![r, c])).card < t) ∧
        (∀ c : Fin t, (Finset.univ.image (fun r ↦ f ![r, c])).card < t) ∧
        (Finset.univ.image (fun i : Fin t ↦ f ![i, i])).card < t ∧
        (Finset.univ.image (fun i : Fin t ↦ f ![i, Fin.rev i])).card < t) ↔
        IsRainbowFree t 2 f := by
    simp only [card_image_lt_iff_not_injective]
    rw [isRainbowFree_iff_forall_word ht]
    constructor
    · rintro ⟨hrow, hcol, hdiag, hanti⟩ w ⟨j₀, hj₀⟩
      have hvec : ∀ k : Fin t,
          Combinatorics.geometricLineOfWord w k =
            ![Combinatorics.geometricLineOfWord w k 0,
              Combinatorics.geometricLineOfWord w k 1] := by
        intro k
        ext j
        fin_cases j <;> rfl
      have hfun :
          (fun k : Fin t ↦ f (Combinatorics.geometricLineOfWord w k)) =
            (fun k : Fin t ↦ f ![Combinatorics.geometricLineOfWord w k 0,
              Combinatorics.geometricLineOfWord w k 1]) := by
        funext k
        rw [← hvec k]
      rw [hfun]
      rcases hw0 : w 0 with (_ | _) | r <;> rcases hw1 : w 1 with (_ | _) | c
      · have heq : (fun k ↦ f ![Combinatorics.geometricLineOfWord w k 0,
            Combinatorics.geometricLineOfWord w k 1]) =
            (fun k ↦ f ![Fin.rev k, Fin.rev k]) := by
          funext k
          simp [Combinatorics.geometricLineOfWord_def, hw0, hw1]
        rw [heq]
        exact (not_injective_comp_rev (fun i ↦ f ![i, i])).mpr hdiag
      · have heq : (fun k ↦ f ![Combinatorics.geometricLineOfWord w k 0,
            Combinatorics.geometricLineOfWord w k 1]) =
            (fun k ↦ f ![Fin.rev k, k]) := by
          funext k
          simp [Combinatorics.geometricLineOfWord_def, hw0, hw1]
        rw [heq]
        have heq2 : (fun k ↦ f ![Fin.rev k, k]) =
            (fun k ↦ f ![Fin.rev k, Fin.rev (Fin.rev k)]) := by
          funext k
          simp
        rw [heq2]
        exact (not_injective_comp_rev (fun i ↦ f ![i, Fin.rev i])).mpr hanti
      · have heq : (fun k ↦ f ![Combinatorics.geometricLineOfWord w k 0,
            Combinatorics.geometricLineOfWord w k 1]) =
            (fun k ↦ f ![Fin.rev k, c]) := by
          funext k
          simp [Combinatorics.geometricLineOfWord_def, hw0, hw1]
        rw [heq]
        exact (not_injective_comp_rev (fun r ↦ f ![r, c])).mpr (hcol c)
      · have heq : (fun k ↦ f ![Combinatorics.geometricLineOfWord w k 0,
            Combinatorics.geometricLineOfWord w k 1]) =
            (fun k ↦ f ![k, Fin.rev k]) := by
          funext k
          simp [Combinatorics.geometricLineOfWord_def, hw0, hw1]
        rw [heq]
        exact hanti
      · have heq : (fun k ↦ f ![Combinatorics.geometricLineOfWord w k 0,
            Combinatorics.geometricLineOfWord w k 1]) =
            (fun k ↦ f ![k, k]) := by
          funext k
          simp [Combinatorics.geometricLineOfWord_def, hw0, hw1]
        rw [heq]
        exact hdiag
      · have heq : (fun k ↦ f ![Combinatorics.geometricLineOfWord w k 0,
            Combinatorics.geometricLineOfWord w k 1]) =
            (fun k ↦ f ![k, c]) := by
          funext k
          simp [Combinatorics.geometricLineOfWord_def, hw0, hw1]
        rw [heq]
        exact hcol c
      · have heq : (fun k ↦ f ![Combinatorics.geometricLineOfWord w k 0,
            Combinatorics.geometricLineOfWord w k 1]) =
            (fun k ↦ f ![r, Fin.rev k]) := by
          funext k
          simp [Combinatorics.geometricLineOfWord_def, hw0, hw1]
        rw [heq]
        exact (not_injective_comp_rev (fun c ↦ f ![r, c])).mpr (hrow r)
      · have heq : (fun k ↦ f ![Combinatorics.geometricLineOfWord w k 0,
            Combinatorics.geometricLineOfWord w k 1]) =
            (fun k ↦ f ![r, k]) := by
          funext k
          simp [Combinatorics.geometricLineOfWord_def, hw0, hw1]
        rw [heq]
        exact hrow r
      · exfalso
        fin_cases j₀
        · simp [hw0] at hj₀
        · simp [hw1] at hj₀
    · intro hw
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro r
        have h := hw ![Sum.inr r, Sum.inl true] ⟨1, rfl⟩
        have heq : (fun k : Fin t ↦ f (Combinatorics.geometricLineOfWord
            ![Sum.inr r, Sum.inl true] k)) = (fun c : Fin t ↦ f ![r, c]) := by
          funext c
          congr 1
          ext j
          fin_cases j <;> simp [Combinatorics.geometricLineOfWord_def]
        rwa [heq] at h
      · intro c
        have h := hw ![Sum.inl true, Sum.inr c] ⟨0, rfl⟩
        have heq : (fun k : Fin t ↦ f (Combinatorics.geometricLineOfWord
            ![Sum.inl true, Sum.inr c] k)) = (fun r : Fin t ↦ f ![r, c]) := by
          funext r
          congr 1
          ext j
          fin_cases j <;> simp [Combinatorics.geometricLineOfWord_def]
        rwa [heq] at h
      · have h := hw ![Sum.inl true, Sum.inl true] ⟨0, rfl⟩
        have heq : (fun k : Fin t ↦ f (Combinatorics.geometricLineOfWord
            ![Sum.inl true, Sum.inl true] k)) = (fun i : Fin t ↦ f ![i, i]) := by
          funext i
          congr 1
          ext j
          fin_cases j <;> simp [Combinatorics.geometricLineOfWord_def]
        rwa [heq] at h
      · have h := hw ![Sum.inl true, Sum.inl false] ⟨0, rfl⟩
        have heq : (fun k : Fin t ↦ f (Combinatorics.geometricLineOfWord
            ![Sum.inl true, Sum.inl false] k)) = (fun i : Fin t ↦ f ![i, Fin.rev i]) := by
          funext i
          congr 1
          ext j
          fin_cases j <;> simp [Combinatorics.geometricLineOfWord_def]
        rwa [heq] at h
  rw [isAntiLatinSquare_def]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨hbal.mp h1, hrf.mp ⟨h2, h3, h4, h5⟩⟩
  · rintro ⟨h1, h2⟩
    rcases hrf.mpr h2 with ⟨hrow, hcol, hdiag, hanti⟩
    exact ⟨hbal.mpr h1, hrow, hcol, hdiag, hanti⟩

/-- Explicit `4 × 4` anti-Latin square formed by four constant `2 × 2` blocks of symbols
`0, 1, 2, 3`. -/
@[expose] def baseAntiLatin4 : Fin 4 → Fin 4 → Fin 4 :=
  fun r c ↦ ⟨(if r.1 < 2 then 0 else 1) + (if c.1 < 2 then 0 else 2), by split_ifs <;> omega⟩

/-- Definitional unfolding of `baseAntiLatin4` as an explicit `4 × 4` matrix. -/
lemma baseAntiLatin4_def :
    baseAntiLatin4 =
      ![![0, 0, 2, 2],
        ![0, 0, 2, 2],
        ![1, 1, 3, 3],
        ![1, 1, 3, 3]] := by
  funext r c
  fin_cases r <;> fin_cases c <;> decide

/-- `baseAntiLatin4` is a `4 × 4` anti-Latin square. -/
theorem isAntiLatinSquare_baseAntiLatin4 : IsAntiLatinSquare 4 baseAntiLatin4 := by
  rw [isAntiLatinSquare_def]
  decide

/-- Border extension constructing a `(t + 1) × (t + 1)` anti-Latin square from a `t × t`
anti-Latin square `A` (`t ≥ 4`) by adding a new left-hand column (`0`) and bottom row (`t`)
containing `t + 1` copies of the new symbol `t` and one additional copy of each symbol `< t`. -/
def extendAntiLatin (t : ℕ) (ht : 4 ≤ t) (A : Fin t → Fin t → Fin t) :
    Fin (t + 1) → Fin (t + 1) → Fin (t + 1) :=
  fun r c ↦
    if hr : r.1 < t then
      if hc : 0 < c.1 then
        ⟨(A ⟨r.1, hr⟩ ⟨c.1 - 1, by omega⟩).1, by omega⟩
      else
        if r.1 ≤ t - 2 then ⟨t, by omega⟩ else ⟨0, by omega⟩
    else
      if c.1 = 0 then ⟨1, by omega⟩
      else if hc2 : c.1 ≤ t - 2 then ⟨c.1 + 1, by omega⟩
      else ⟨t, by omega⟩

/-- Definitional unfolding of `extendAntiLatin`. -/
lemma extendAntiLatin_def (t : ℕ) (ht : 4 ≤ t) (A : Fin t → Fin t → Fin t) :
    extendAntiLatin t ht A =
      fun r c ↦
        if hr : r.1 < t then
          if hc : 0 < c.1 then
            ⟨(A ⟨r.1, hr⟩ ⟨c.1 - 1, by omega⟩).1, by omega⟩
          else
            if r.1 ≤ t - 2 then ⟨t, by omega⟩ else ⟨0, by omega⟩
        else
          if c.1 = 0 then ⟨1, by omega⟩
          else if hc2 : c.1 ≤ t - 2 then ⟨c.1 + 1, by omega⟩
          else ⟨t, by omega⟩ := by
  funext r c
  rw [extendAntiLatin]

private lemma extendAntiLatin_castSucc_succ {t : ℕ} (ht : 4 ≤ t) (A : Fin t → Fin t → Fin t)
    (r c : Fin t) :
    extendAntiLatin t ht A r.castSucc c.succ = (A r c).castSucc := by
  rw [extendAntiLatin_def]
  simp only [Fin.val_castSucc, Fin.isLt, ↓reduceDIte, Fin.val_succ, Nat.succ_pos',
    Nat.add_sub_cancel]
  ext
  simp

private lemma extendAntiLatin_castSucc_zero_le {t : ℕ} (ht : 4 ≤ t)
    (A : Fin t → Fin t → Fin t) (r : Fin t) (hr : r.1 ≤ t - 2) :
    extendAntiLatin t ht A r.castSucc 0 = ⟨t, Nat.lt_succ_self t⟩ := by
  rw [extendAntiLatin_def]
  simp [r.2, hr]

private lemma extendAntiLatin_castSucc_zero_last {t : ℕ} (ht : 4 ≤ t)
    (A : Fin t → Fin t → Fin t) :
    extendAntiLatin t ht A ⟨t - 1, by omega⟩ 0 = 0 := by
  rw [extendAntiLatin_def]
  have h1 : t - 1 < t := by omega
  have h2 : ¬ t - 1 ≤ t - 2 := by omega
  simp only [h1, ↓reduceDIte, Fin.val_zero, lt_self_iff_false, h2, ↓reduceIte]
  rfl

private lemma extendAntiLatin_last_zero {t : ℕ} (ht : 4 ≤ t) (A : Fin t → Fin t → Fin t) :
    extendAntiLatin t ht A ⟨t, Nat.lt_succ_self t⟩ 0 = 1 := by
  rw [extendAntiLatin_def]
  simp only [lt_self_iff_false, ↓reduceDIte, Fin.val_zero, ↓reduceIte]
  ext
  simp [Nat.mod_eq_of_lt (by omega : 1 < t + 1)]

private lemma extendAntiLatin_last_mid {t : ℕ} (ht : 4 ≤ t) (A : Fin t → Fin t → Fin t)
    (c : Fin (t + 1)) (hc1 : 1 ≤ c.1) (hc2 : c.1 ≤ t - 2) :
    extendAntiLatin t ht A ⟨t, Nat.lt_succ_self t⟩ c = ⟨c.1 + 1, by omega⟩ := by
  rw [extendAntiLatin_def]
  have hc0 : c.1 ≠ 0 := by omega
  simp [hc0, hc2]

private lemma extendAntiLatin_last_ge {t : ℕ} (ht : 4 ≤ t) (A : Fin t → Fin t → Fin t)
    (c : Fin (t + 1)) (hc : t - 1 ≤ c.1) :
    extendAntiLatin t ht A ⟨t, Nat.lt_succ_self t⟩ c = ⟨t, Nat.lt_succ_self t⟩ := by
  rw [extendAntiLatin_def]
  have hc0 : c.1 ≠ 0 := by omega
  have hc2 : ¬ c.1 ≤ t - 2 := by omega
  simp [hc0, hc2]

private lemma card_image_lt_of_ne_eq {t : ℕ} {α : Type*} [DecidableEq α]
    (u : Fin (t + 1) → α) {i j : Fin (t + 1)} (hij : i ≠ j) (heq : u i = u j) :
    (Finset.univ.image u).card < t + 1 := by
  have hsub : Finset.univ.image u ⊆ (Finset.univ.erase i).image u := by
    intro y hy
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hy
    by_cases hki : k = i
    · rw [hki, heq]
      exact Finset.mem_image_of_mem u (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    · exact Finset.mem_image_of_mem u (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)
  calc (Finset.univ.image u).card
      ≤ ((Finset.univ.erase i).image u).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.erase i).card := Finset.card_image_le
    _ = t := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      omega
    _ < t + 1 := Nat.lt_succ_self t

private lemma card_image_lt_of_extend {t : ℕ} (u : Fin (t + 1) → Fin (t + 1))
    (v : Fin t → Fin t) (e : Fin t → Fin (t + 1)) (k₀ : Fin (t + 1))
    (hcov : ∀ j : Fin (t + 1), j = k₀ ∨ ∃ i : Fin t, j = e i)
    (hagree : ∀ i : Fin t, u (e i) = (v i).castSucc)
    (hv : (Finset.univ.image v).card < t) :
    (Finset.univ.image u).card < t + 1 := by
  have hsub : Finset.univ.image u ⊆ insert (u k₀) ((Finset.univ.image v).image Fin.castSucc) := by
    intro y hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    rcases hcov j with rfl | ⟨i, rfl⟩
    · exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      rw [hagree i]
      exact Finset.mem_image_of_mem Fin.castSucc
        (Finset.mem_image_of_mem v (Finset.mem_univ i))
  calc (Finset.univ.image u).card
      ≤ (insert (u k₀) ((Finset.univ.image v).image Fin.castSucc)).card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.univ.image v).image Fin.castSucc).card + 1 := Finset.card_insert_le _ _
    _ ≤ (Finset.univ.image v).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ < t + 1 := Nat.add_lt_add_right hv 1

/-- The border extension `extendAntiLatin` preserves the anti-Latin square property for every
`t ≥ 4`. -/
theorem isAntiLatinSquare_extendAntiLatin {t : ℕ} (ht : 4 ≤ t) {A : Fin t → Fin t → Fin t}
    (hA : IsAntiLatinSquare t A) :
    IsAntiLatinSquare (t + 1) (extendAntiLatin t ht A) := by
  rcases (isAntiLatinSquare_def t A).mp hA with ⟨hcount, hrow, hcol, _, hanti⟩
  rw [isAntiLatinSquare_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s
    have hsplit :
        (Finset.univ.filter fun p : Fin (t + 1) × Fin (t + 1) ↦
            extendAntiLatin t ht A p.1 p.2 = s).card =
          (∑ r : Fin t, ∑ c : Fin t, if (A r c).castSucc = s then 1 else 0) +
          (Finset.univ.filter fun r : Fin t ↦
            extendAntiLatin t ht A r.castSucc 0 = s).card +
          (Finset.univ.filter fun c : Fin (t + 1) ↦
            extendAntiLatin t ht A ⟨t, Nat.lt_succ_self t⟩ c = s).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
      have hinner :
          ∑ r : Fin t, ∑ c : Fin (t + 1),
              (if extendAntiLatin t ht A r.castSucc c = s then 1 else 0) =
            (∑ r : Fin t, ∑ c : Fin t, if (A r c).castSucc = s then 1 else 0) +
            (Finset.univ.filter fun r : Fin t ↦
              extendAntiLatin t ht A r.castSucc 0 = s).card := by
        simp_rw [Fin.sum_univ_succ, extendAntiLatin_castSucc_succ]
        rw [Finset.sum_add_distrib, Finset.card_filter, add_comm]
      dsimp only [Fin.last] at *
      rw [hinner]
      simp only [Finset.card_filter, add_assoc]
    have hold :
        ∑ r : Fin t, ∑ c : Fin t, (if (A r c).castSucc = s then 1 else 0) =
          if s.1 < t then t else 0 := by
      split_ifs with hs
      · let s' : Fin t := ⟨s.1, hs⟩
        have heq : ∀ r c : Fin t, ((A r c).castSucc = s) ↔ (A r c = s') := fun r c ↦ by
          simp [Fin.ext_iff, s']
        simp_rw [heq, ← Fintype.sum_prod_type', ← Finset.card_filter]
        exact hcount s'
      · have hne : ∀ r c : Fin t, (A r c).castSucc ≠ s := fun r c h ↦ by
          have hv := congrArg Fin.val h
          simp only [Fin.val_castSucc] at hv
          exact hs (hv ▸ (A r c).2)
        simp [hne]
    have hcol0 :
        (Finset.univ.filter fun r : Fin t ↦ extendAntiLatin t ht A r.castSucc 0 = s).card =
          if s.1 = t then t - 1 else if s.1 = 0 then 1 else 0 := by
      by_cases hst : s.1 = t
      · have hset :
            Finset.univ.filter (fun r : Fin t ↦ extendAntiLatin t ht A r.castSucc 0 = s) =
              Finset.univ.erase ⟨t - 1, by omega⟩ := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
            Fin.ext_iff]
          by_cases hr : r.1 ≤ t - 2
          · rw [extendAntiLatin_castSucc_zero_le ht A r hr]
            have hne : r.1 ≠ t - 1 := by omega
            simp [hst, hne]
          · have hr1 : r.1 = t - 1 := by have := r.2; omega
            have hrr : r.castSucc = ⟨t - 1, by omega⟩ := Fin.ext hr1
            rw [hrr, extendAntiLatin_castSucc_zero_last ht A]
            have hne0 : (0 : ℕ) ≠ s.1 := by omega
            simp [hr1, hne0]
        simp only [hst, ↓reduceIte]
        rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      · simp only [hst, ↓reduceIte]
        by_cases hs0 : s.1 = 0
        · have hset :
              Finset.univ.filter (fun r : Fin t ↦ extendAntiLatin t ht A r.castSucc 0 = s) =
                {⟨t - 1, by omega⟩} := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]
            by_cases hr : r.1 ≤ t - 2
            · rw [extendAntiLatin_castSucc_zero_le ht A r hr]
              have hne1 : t ≠ s.1 := fun h ↦ hst h.symm
              have hne2 : r.1 ≠ t - 1 := by omega
              simp [hne1, hne2]
            · have hr1 : r.1 = t - 1 := by have := r.2; omega
              have hrr : r.castSucc = ⟨t - 1, by omega⟩ := Fin.ext hr1
              rw [hrr, extendAntiLatin_castSucc_zero_last ht A]
              simp [hr1, hs0]
          simp only [hs0, ↓reduceIte]
          rw [hset, Finset.card_singleton]
        · have hset :
              Finset.univ.filter (fun r : Fin t ↦ extendAntiLatin t ht A r.castSucc 0 = s) = ∅ := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            by_cases hr : r.1 ≤ t - 2
            · rw [extendAntiLatin_castSucc_zero_le ht A r hr]
              intro h
              exact hst (congrArg Fin.val h).symm
            · have hr1 : r.1 = t - 1 := by have := r.2; omega
              have hrr : r.castSucc = ⟨t - 1, by omega⟩ := Fin.ext hr1
              rw [hrr, extendAntiLatin_castSucc_zero_last ht A]
              intro h
              exact hs0 (congrArg Fin.val h).symm
          simp only [hs0, ↓reduceIte]
          rw [hset, Finset.card_empty]
    have hrowlast :
        (Finset.univ.filter fun c : Fin (t + 1) ↦
            extendAntiLatin t ht A ⟨t, Nat.lt_succ_self t⟩ c = s).card =
          if s.1 = t then 2 else if s.1 = 0 then 0 else 1 := by
      by_cases hst : s.1 = t
      · have hset :
            Finset.univ.filter (fun c : Fin (t + 1) ↦
                extendAntiLatin t ht A ⟨t, Nat.lt_succ_self t⟩ c = s) =
              {⟨t - 1, by omega⟩, ⟨t, Nat.lt_succ_self t⟩} := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]
          by_cases hc0 : c.1 = 0
          · have hc : c = 0 := Fin.ext hc0
            rw [hc, extendAntiLatin_last_zero ht A]
            simp [Nat.mod_eq_of_lt (by omega : 1 < t + 1), hst]; omega
          · by_cases hc2 : c.1 ≤ t - 2
            · rw [extendAntiLatin_last_mid ht A c (by omega) hc2]
              simp [hst]; omega
            · have hge : t - 1 ≤ c.1 := by omega
              rw [extendAntiLatin_last_ge ht A c hge]
              simp only [hst, true_iff]
              have := c.2
              omega
        have hne : (⟨t - 1, by omega⟩ : Fin (t + 1)) ≠ ⟨t, Nat.lt_succ_self t⟩ :=
          Fin.ne_of_val_ne (by dsimp only; omega)
        simp only [hst, ↓reduceIte]
        rw [hset, Finset.card_pair hne]
      · simp only [hst, ↓reduceIte]
        by_cases hs0 : s.1 = 0
        · have hset :
              Finset.univ.filter (fun c : Fin (t + 1) ↦
                  extendAntiLatin t ht A ⟨t, Nat.lt_succ_self t⟩ c = s) = ∅ := by
            ext c
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            by_cases hc0 : c.1 = 0
            · have hc : c = 0 := Fin.ext hc0
              rw [hc, extendAntiLatin_last_zero ht A]
              intro h
              have hv := congrArg Fin.val h
              simp [Nat.mod_eq_of_lt (by omega : 1 < t + 1)] at hv
              omega
            · by_cases hc2 : c.1 ≤ t - 2
              · rw [extendAntiLatin_last_mid ht A c (by omega) hc2]
                intro h
                have hv := congrArg Fin.val h
                simp at hv
                omega
              · rw [extendAntiLatin_last_ge ht A c (by omega)]
                intro h
                exact hst (congrArg Fin.val h).symm
          simp only [hs0, ↓reduceIte]
          rw [hset, Finset.card_empty]
        · simp only [hs0, ↓reduceIte]
          by_cases hs1 : s.1 = 1
          · have hset :
                Finset.univ.filter (fun c : Fin (t + 1) ↦
                    extendAntiLatin t ht A ⟨t, Nat.lt_succ_self t⟩ c = s) = {0} := by
              ext c
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                Fin.ext_iff]
              by_cases hc0 : c.1 = 0
              · have hc : c = 0 := Fin.ext hc0
                rw [hc, extendAntiLatin_last_zero ht A]
                simp [Nat.mod_eq_of_lt (by omega : 1 < t + 1), hs1]
              · by_cases hc2 : c.1 ≤ t - 2
                · rw [extendAntiLatin_last_mid ht A c (by omega) hc2]
                  simp [hs1]
                · rw [extendAntiLatin_last_ge ht A c (by omega)]
                  have hts : t ≠ s.1 := fun h ↦ hst h.symm
                  simp [hts, hc0]
            rw [hset, Finset.card_singleton]
          · have hs2 : 2 ≤ s.1 ∧ s.1 ≤ t - 1 := by have := s.2; omega
            have hset :
                Finset.univ.filter (fun c : Fin (t + 1) ↦
                    extendAntiLatin t ht A ⟨t, Nat.lt_succ_self t⟩ c = s) =
                  {⟨s.1 - 1, by omega⟩} := by
              ext c
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                Fin.ext_iff]
              by_cases hc0 : c.1 = 0
              · have hc : c = 0 := Fin.ext hc0
                rw [hc, extendAntiLatin_last_zero ht A]
                simp [Nat.mod_eq_of_lt (by omega : 1 < t + 1)]; omega
              · by_cases hc2 : c.1 ≤ t - 2
                · rw [extendAntiLatin_last_mid ht A c (by omega) hc2]
                  simp; omega
                · rw [extendAntiLatin_last_ge ht A c (by omega)]
                  have hts : t ≠ s.1 := fun h ↦ hst h.symm
                  simp [hts]; omega
            rw [hset, Finset.card_singleton]
    rw [hsplit, hold, hcol0, hrowlast]
    have hlt := s.2
    split_ifs <;> omega
  · intro r
    rcases Fin.eq_castSucc_or_eq_last r with ⟨r', rfl⟩ | rfl
    · refine card_image_lt_of_extend (extendAntiLatin t ht A r'.castSucc) (A r') Fin.succ 0
        (fun j ↦ ?_) (fun i ↦ extendAntiLatin_castSucc_succ ht A r' i) (hrow r')
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i, rfl⟩
    · refine card_image_lt_of_ne_eq (extendAntiLatin t ht A ⟨t, Nat.lt_succ_self t⟩)
        (i := ⟨t - 1, by omega⟩) (j := ⟨t, Nat.lt_succ_self t⟩)
        (Fin.ne_of_val_ne (by dsimp only; omega)) ?_
      rw [extendAntiLatin_last_ge ht A ⟨t - 1, by omega⟩ (by dsimp only; omega),
        extendAntiLatin_last_ge ht A ⟨t, Nat.lt_succ_self t⟩ (by dsimp only; omega)]
  · intro c
    rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨c', rfl⟩
    · refine card_image_lt_of_ne_eq (fun r ↦ extendAntiLatin t ht A r 0)
        (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (Fin.ne_of_val_ne (by dsimp only; omega)) ?_
      have h0 : (⟨0, by omega⟩ : Fin (t + 1)) = (⟨0, by omega⟩ : Fin t).castSucc := rfl
      have h1 : (⟨1, by omega⟩ : Fin (t + 1)) = (⟨1, by omega⟩ : Fin t).castSucc := rfl
      rw [h0, h1,
        extendAntiLatin_castSucc_zero_le ht A ⟨0, by omega⟩ (by dsimp only; omega),
        extendAntiLatin_castSucc_zero_le ht A ⟨1, by omega⟩ (by dsimp only; omega)]
    · refine card_image_lt_of_extend (fun r ↦ extendAntiLatin t ht A r c'.succ)
        (fun r' ↦ A r' c') Fin.castSucc ⟨t, Nat.lt_succ_self t⟩ (fun j ↦ ?_)
        (fun i ↦ extendAntiLatin_castSucc_succ ht A i c') (hcol c')
      rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
      · exact Or.inr ⟨i, rfl⟩
      · exact Or.inl rfl
  · refine card_image_lt_of_ne_eq (fun i ↦ extendAntiLatin t ht A i i)
      (i := 0) (j := ⟨t, Nat.lt_succ_self t⟩)
      (Fin.ne_of_val_ne (by simp only [Fin.val_zero]; omega)) ?_
    have h0 : (0 : Fin (t + 1)) = (⟨0, by omega⟩ : Fin t).castSucc := rfl
    have h00 : extendAntiLatin t ht A 0 0 = ⟨t, Nat.lt_succ_self t⟩ := by
      rw [h0]
      exact extendAntiLatin_castSucc_zero_le ht A ⟨0, by omega⟩ (by dsimp only; omega)
    have htt :
        extendAntiLatin t ht A ⟨t, Nat.lt_succ_self t⟩ ⟨t, Nat.lt_succ_self t⟩ =
          ⟨t, Nat.lt_succ_self t⟩ :=
      extendAntiLatin_last_ge ht A ⟨t, Nat.lt_succ_self t⟩ (by dsimp only; omega)
    rw [h00, htt]
  · refine card_image_lt_of_extend (fun i ↦ extendAntiLatin t ht A i (Fin.rev i))
      (fun i' ↦ A i' (Fin.rev i')) Fin.castSucc ⟨t, Nat.lt_succ_self t⟩
      (fun j ↦ ?_) (fun i' ↦ ?_) hanti
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
      · exact Or.inr ⟨i, rfl⟩
      · exact Or.inl rfl
    · have hrev : Fin.rev i'.castSucc = (Fin.rev i').succ := by
        ext
        simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
        have := i'.2
        omega
      rw [hrev, extendAntiLatin_castSucc_succ ht A i' (Fin.rev i')]

/-- Recursive family of `t × t` anti-Latin squares defined for all `t ≥ 4`. -/
def antiLatinSquare : (t : ℕ) → 4 ≤ t → Fin t → Fin t → Fin t
  | 0, ht => absurd ht (by decide)
  | 1, ht => absurd ht (by decide)
  | 2, ht => absurd ht (by decide)
  | 3, ht => absurd ht (by decide)
  | 4, _ => baseAntiLatin4
  | k + 5, _ => extendAntiLatin (k + 4) (by omega) (antiLatinSquare (k + 4) (by omega))

/-- Base value of `antiLatinSquare` at `t = 4`. -/
lemma antiLatinSquare_four (ht : 4 ≤ 4) : antiLatinSquare 4 ht = baseAntiLatin4 := by
  rw [antiLatinSquare]

/-- Recursive step of `antiLatinSquare` at `t = k + 5`. -/
lemma antiLatinSquare_succ (k : ℕ) (ht : 4 ≤ k + 5) :
    antiLatinSquare (k + 5) ht =
      extendAntiLatin (k + 4) (by omega) (antiLatinSquare (k + 4) (by omega)) := by
  rw [antiLatinSquare]

/-- Every `antiLatinSquare t ht` for `t ≥ 4` is an anti-Latin square. -/
theorem isAntiLatinSquare_antiLatinSquare {t : ℕ} (ht : 4 ≤ t) :
    IsAntiLatinSquare t (antiLatinSquare t ht) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 4 := ⟨t - 4, by omega⟩
  induction k with
  | zero =>
    rw [antiLatinSquare_four]
    exact isAntiLatinSquare_baseAntiLatin4
  | succ k ih =>
    rw [antiLatinSquare_succ]
    exact isAntiLatinSquare_extendAntiLatin (by omega) (ih (by omega))

/-- For every `t ≥ 4`, there exists a balanced rainbow-free `t`-coloring of `C_t^2`. -/
theorem exists_balanced_rainbowFree_dim_two {t : ℕ} (ht : 4 ≤ t) :
    ∃ f : (Fin 2 → Fin t) → Fin t, IsBalancedColoring f ∧ IsRainbowFree t 2 f := by
  let f : (Fin 2 → Fin t) → Fin t := fun x ↦ antiLatinSquare t ht (x 0) (x 1)
  have hmat : (fun i j ↦ f ![i, j]) = antiLatinSquare t ht := by
    funext i j
    simp [f]
  refine ⟨f, (isAntiLatinSquare_iff_isBalanced_and_isRainbowFree (by omega) f).mp ?_⟩
  rw [hmat]
  exact isAntiLatinSquare_antiLatinSquare ht

end AntiLatinSquares

end Papers.arxiv_2403_13726
