module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Petr, Pavel Turek, "Towards
   odd-sunflowers: Temperate families and lightnings", arXiv:2406.18437,
   https://arxiv.org/abs/2406.18437, DOI: https://doi.org/10.1016/j.jcta.2025.106133. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.OddSunflowerBound
public import Papers.arxiv_2406_18437.Temperate

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.NormNum

/-!
# Odd-Sunflowers, Extremal Bounds, and Temperate Set Families

This module formalizes Subsection 1.1 and the Concluding Remarks (`Bubbling-up Lemma`) of Jan Petr
and Pavel Turek, *Towards odd-sunflowers: temperate families and lightnings* (`arXiv:2406.18437`,
`main.tex`), built over
`PaperLib.Combinatorics.SetFamily.{OddSunflower, OddSunflowerBound, LayerShadow}`,
`PaperLib.Combinatorics.FormalizedPaper.Sunflower`, and `Papers.arxiv_2406_18437.Temperate`:

1. **Extremal functions `fEven`, `fEvenWithEmpty`, and `fOdd`**: maximal cardinalities of
   even-sunflower-free and odd-sunflower-free families of nonempty subsets of `Fin n`, together with
   the variant `fEvenWithEmpty` permitting `∅`. We prove `fEven n = n` (`Theorem thm:even`) and
   `fEvenWithEmpty n = n + 1`, demonstrating that excluding `∅` is necessary for `f_even(n) = n`.
2. **Erdős–Rado sunflower bound and strict-`<` sharpness**: from
   `Finset.exists_sunflower_of_card_lt` we derive `#ℱ ≤ w ! * (r - 1) ^ w` for `3 ≤ r` whenever `ℱ`
   contains no `IsRSunflowerOf r` subfamily, and construct `[Nontrivial]` counterexamples at `w = 0`
   and `w = 1` refuting the strict `<` bound stated in `main.tex`.
3. **Odd-sunflower-free bridges to `1`-temperateness and nonemptiness errata**: proving via `ZMod 2`
   linear independence that every odd-sunflower-free family `ℱ` satisfies `layerSubDeg ℱ A ≤ #A`
   (when all members are nonempty) and unconditionally `layerSubDeg ℱ A ≤ #A + 1`, hence
   `IsTemperate ℱ t` for every `1 ≤ t` (even permitting `∅ ∈ ℱ`); packaging sunflower-freeness,
   `Set.Intersecting`, and `1`-temperateness (`isOddSunflowerFree_properties`); and exhibiting
   `Fin 2` witnesses where `∅ ∈ ℱ` attains `layerSubDeg ℱ A = #A + 1`, breaks `Set.Intersecting`,
   and breaks the `3`-sunflower-to-odd-sunflower implication.
4. **Frankl–Pach–Pálvölgyi lower bounds and small-`n` refutation**: `3 ^ (n / 3) ≤ fOdd n` for
   `1 ≤ n`, `((1502 : ℚ) / 1000) ^ 4 < (fOdd 4 : ℚ)`, the full asymptotic bound
   `∃ N₀, ∀ n ≥ N₀, ((1502 : ℚ) / 1000) ^ n < (fOdd n : ℚ)` (`fOdd_gt_fpp_const_eventually`),
   exact values `fOdd 0 = 0`, `fOdd 1 = 1`, `fOdd 2 = 2`, `fOdd 3 = 3`, and
   `(fOdd n : ℚ) < ((1502 : ℚ) / 1000) ^ n` for all `n ≤ 3`.
5. **Bubbling-up lemma and sharpness witnesses**: direct proof of the
   exact source formulation `bubblingUp_pred` with hypothesis `#B = #A - 1`, a `[Nontrivial]`
   `Fin 3` positive witness, and `[Nontrivial]` `Fin 4` / `Fin 5` sharpness witnesses for `C ⊂ B`
   and `#B = #A - 1`.

## Main declarations

- `fEven`, `fEven_def`, `le_fEven_of_isEvenSunflowerFree`, `fEven_le_iff`, `exists_card_eq_fEven`,
  `fEven_eq`.
- `fEvenWithEmpty`, `fEvenWithEmpty_def`, `le_fEvenWithEmpty_of_isEvenSunflowerFree`,
  `fEvenWithEmpty_le_iff`, `exists_card_eq_fEvenWithEmpty`, `fEvenWithEmpty_eq`.
- `fOdd`, `fOdd_def`, `le_fOdd_of_isOddSunflowerFree`, `fOdd_le_iff`, `exists_card_eq_fOdd`.
- `card_le_factorial_mul_pow_of_not_isRSunflowerOf`,
  `exists_counterexample_erdos_rado_strict_zero`, `exists_counterexample_erdos_rado_strict_one`.
- `layerSubDeg_le_card_of_isOddSunflowerFree`,
  `layerSubDeg_le_card_add_one_of_isOddSunflowerFree`, `isTemperate_of_isOddSunflowerFree`,
  `isOddSunflowerFree_properties`, `isOddSunflowerFree_empty_allowed_witness`,
  `exists_counterexample_empty_oddSunflower_bridges`.
- `pow_div_three_le_fOdd`, `fOdd_four_gt_fpp_const`, `fOdd_gt_fpp_const_eventually`, `fOdd_zero`,
  `fOdd_one`, `fOdd_two`, `fOdd_three`, `fOdd_lt_fpp_const_of_le_three`.
- `bubblingUp_pred`, `bubblingUp_pred_witness_fin_three`,
  `not_bubblingUp_without_ssubset_witness_fin_four`,
  `not_bubblingUp_without_card_pred_witness_fin_five`.

## Source correspondence

From `main.tex` (`arXiv:2406.18437`):

- Subsection 1.1 (`line 163`): `card_le_factorial_mul_pow_of_not_isRSunflowerOf`,
  `exists_counterexample_erdos_rado_strict_zero`, `exists_counterexample_erdos_rado_strict_one`.
- Subsection 1.1 (`lines 171, 187–189`): `layerSubDeg_le_card_of_isOddSunflowerFree`,
  `layerSubDeg_le_card_add_one_of_isOddSunflowerFree`, `isTemperate_of_isOddSunflowerFree`,
  `isOddSunflowerFree_properties`, `isOddSunflowerFree_empty_allowed_witness`,
  `exists_counterexample_empty_oddSunflower_bridges`.
- Subsection 1.1 (`lines 173–177`, ): `fEven`, `fEven_def`,
  `le_fEven_of_isEvenSunflowerFree`, `fEven_le_iff`, `exists_card_eq_fEven`, `fEven_eq`,
  `fEvenWithEmpty`, `fEvenWithEmpty_def`, `le_fEvenWithEmpty_of_isEvenSunflowerFree`,
  `fEvenWithEmpty_le_iff`, `exists_card_eq_fEvenWithEmpty`, `fEvenWithEmpty_eq`.
- Subsection 1.1 (`lines 173, 179–183`): `fOdd`, `fOdd_def`, `le_fOdd_of_isOddSunflowerFree`,
  `fOdd_le_iff`, `exists_card_eq_fOdd`, `pow_div_three_le_fOdd`, `fOdd_four_gt_fpp_const`,
  `fOdd_gt_fpp_const_eventually`, `fOdd_zero`, `fOdd_one`, `fOdd_two`, `fOdd_three`,
  `fOdd_lt_fpp_const_of_le_three`.
- Concluding remarks (`lines 338–346`, ): `bubblingUp_pred`,
  `bubblingUp_pred_witness_fin_three`, `not_bubblingUp_without_ssubset_witness_fin_four`,
  `not_bubblingUp_without_card_pred_witness_fin_five`.

## Formalization Notes

See `README.md#formalization-notes` for details of the four Subsection 1.1 edge cases
resolved and witnessed here: strict `<` in Erdős–Rado at `w ∈ {0, 1}` (`line 163`), nonemptiness
in odd-sunflower bridges (`lines 171, 188`), nonemptiness in `f_even(n) = n` (`lines 173–177`),
and the asymptotic threshold in `f_odd(n) > 1.502 ^ n` (`lines 181–183`).
-/

@[expose] public section

namespace Papers.arxiv_2406_18437

open Finset Nat PaperLib.Finset

/-! ### 1. Extremal functions `fEven`, `fEvenWithEmpty`, and `fOdd` -/

section ExtremalFunctions

/-- Maximum cardinality of an even-sunflower-free family of nonempty subsets of `Fin n`. -/
noncomputable def fEven (n : ℕ) : ℕ :=
  (@Finset.filter _ (fun ℱ : Finset (Finset (Fin n)) ↦
      IsEvenSunflowerFree ℱ ∧ ∀ A ∈ ℱ, A.Nonempty)
    (Classical.decPred _) (univ : Finset (Finset (Fin n))).powerset).sup Finset.card

/-- Definitional unfolding of `fEven`. -/
theorem fEven_def (n : ℕ) :
    fEven n = (@Finset.filter _ (fun ℱ : Finset (Finset (Fin n)) ↦
        IsEvenSunflowerFree ℱ ∧ ∀ A ∈ ℱ, A.Nonempty)
      (Classical.decPred _) (univ : Finset (Finset (Fin n))).powerset).sup Finset.card :=
  rfl

/-- Maximum cardinality of an even-sunflower-free family of subsets of `Fin n` (permitting `∅`). -/
noncomputable def fEvenWithEmpty (n : ℕ) : ℕ :=
  (@Finset.filter _ (IsEvenSunflowerFree (α := Fin n))
    (Classical.decPred _) (univ : Finset (Finset (Fin n))).powerset).sup Finset.card

/-- Definitional unfolding of `fEvenWithEmpty`. -/
theorem fEvenWithEmpty_def (n : ℕ) :
    fEvenWithEmpty n = (@Finset.filter _ (IsEvenSunflowerFree (α := Fin n))
      (Classical.decPred _) (univ : Finset (Finset (Fin n))).powerset).sup Finset.card :=
  rfl

/-- Maximum cardinality of an odd-sunflower-free family of nonempty subsets of `Fin n`. -/
noncomputable def fOdd (n : ℕ) : ℕ :=
  (@Finset.filter _ (fun ℱ : Finset (Finset (Fin n)) ↦
      IsOddSunflowerFree ℱ ∧ ∀ A ∈ ℱ, A.Nonempty)
    (Classical.decPred _) (univ : Finset (Finset (Fin n))).powerset).sup Finset.card

/-- Definitional unfolding of `fOdd`. -/
theorem fOdd_def (n : ℕ) :
    fOdd n = (@Finset.filter _ (fun ℱ : Finset (Finset (Fin n)) ↦
        IsOddSunflowerFree ℱ ∧ ∀ A ∈ ℱ, A.Nonempty)
      (Classical.decPred _) (univ : Finset (Finset (Fin n))).powerset).sup Finset.card :=
  rfl

private lemma mem_filter_classical {γ : Type*} {s : Finset γ} {p : γ → Prop} {x : γ} :
    x ∈ @Finset.filter _ p (Classical.decPred _) s ↔ x ∈ s ∧ p x :=
  @mem_filter _ p (Classical.decPred _) s x

private lemma sup_le_classical {γ : Type*} {s : Finset γ} {p : γ → Prop} {f : γ → ℕ} {m : ℕ} :
    (@Finset.filter _ p (Classical.decPred _) s).sup f ≤ m ↔ ∀ x ∈ s, p x → f x ≤ m := by
  rw [Finset.sup_le_iff]
  refine ⟨fun h x hx hp ↦ h x (mem_filter_classical.mpr ⟨hx, hp⟩), fun h x hx ↦ ?_⟩
  obtain ⟨hxs, hxp⟩ := mem_filter_classical.mp hx
  exact h x hxs hxp

/-- Every even-sunflower-free family `ℱ` of nonempty subsets of `Fin n` satisfies `#ℱ ≤ fEven n`. -/
theorem le_fEven_of_isEvenSunflowerFree {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsEvenSunflowerFree ℱ) (hne : ∀ A ∈ ℱ, A.Nonempty) : #ℱ ≤ fEven n := by
  rw [fEven_def]
  exact le_sup (mem_filter_classical.mpr ⟨mem_powerset.mpr (subset_univ ℱ), hℱ, hne⟩)

/-- Upper-bound characterization of `fEven`: `fEven n ≤ m` iff every even-sunflower-free family of
nonempty subsets of `Fin n` has cardinality at most `m`. -/
theorem fEven_le_iff {n m : ℕ} :
    fEven n ≤ m ↔
      ∀ ℱ : Finset (Finset (Fin n)),
        IsEvenSunflowerFree ℱ → (∀ A ∈ ℱ, A.Nonempty) → #ℱ ≤ m := by
  rw [fEven_def, sup_le_classical]
  exact ⟨fun h ℱ hfree hne ↦ h ℱ (mem_powerset.mpr (subset_univ ℱ)) ⟨hfree, hne⟩,
    fun h ℱ _ ⟨hfree, hne⟩ ↦ h ℱ hfree hne⟩

/-- There exists an even-sunflower-free family of nonempty subsets of `Fin n` attaining
cardinality `fEven n`. -/
theorem exists_card_eq_fEven (n : ℕ) :
    ∃ ℱ : Finset (Finset (Fin n)),
      IsEvenSunflowerFree ℱ ∧ (∀ A ∈ ℱ, A.Nonempty) ∧ #ℱ = fEven n := by
  let S := @Finset.filter _ (fun ℱ : Finset (Finset (Fin n)) ↦
      IsEvenSunflowerFree ℱ ∧ ∀ A ∈ ℱ, A.Nonempty)
    (Classical.decPred _) (univ : Finset (Finset (Fin n))).powerset
  have hS_ne : S.Nonempty := ⟨∅, mem_filter_classical.mpr
    ⟨empty_mem_powerset _, isEvenSunflowerFree_empty, fun _ h ↦ absurd h (notMem_empty _)⟩⟩
  obtain ⟨ℱ, hℱ, hsup⟩ := exists_mem_eq_sup S hS_ne Finset.card
  obtain ⟨_, hfree, hne⟩ := mem_filter_classical.mp hℱ
  exact ⟨ℱ, hfree, hne, hsup.symm.trans (fEven_def n).symm⟩

/-- **Even-Sunflower Extremal Value**: the maximum cardinality `fEven n` of an even-sunflower-free
family of nonempty subsets of `Fin n` equals `n`. -/
theorem fEven_eq (n : ℕ) : fEven n = n := by
  refine le_antisymm ?_ ?_
  · rw [fEven_le_iff]
    intro ℱ hfree hne
    simpa [Fintype.card_fin] using card_le_card_of_isEvenSunflowerFree hfree hne
  · obtain ⟨hne, hfree, hcard⟩ := isEvenSunflowerFree_singletons (α := Fin n)
    rw [Fintype.card_fin] at hcard
    exact hcard.ge.trans (le_fEven_of_isEvenSunflowerFree hfree hne)

/-- Every even-sunflower-free family `ℱ` of subsets of `Fin n` (even allowing `∅ ∈ ℱ`) satisfies
`#ℱ ≤ fEvenWithEmpty n`. -/
theorem le_fEvenWithEmpty_of_isEvenSunflowerFree {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsEvenSunflowerFree ℱ) : #ℱ ≤ fEvenWithEmpty n := by
  rw [fEvenWithEmpty_def]
  exact le_sup (mem_filter_classical.mpr ⟨mem_powerset.mpr (subset_univ ℱ), hℱ⟩)

/-- Upper-bound characterization of `fEvenWithEmpty`: `fEvenWithEmpty n ≤ m` iff every
even-sunflower-free family on `Fin n` (possibly containing `∅`) has cardinality at most `m`. -/
theorem fEvenWithEmpty_le_iff {n m : ℕ} :
    fEvenWithEmpty n ≤ m ↔
      ∀ ℱ : Finset (Finset (Fin n)), IsEvenSunflowerFree ℱ → #ℱ ≤ m := by
  rw [fEvenWithEmpty_def, sup_le_classical]
  exact ⟨fun h ℱ hfree ↦ h ℱ (mem_powerset.mpr (subset_univ ℱ)) hfree,
    fun h ℱ _ hfree ↦ h ℱ hfree⟩

/-- There exists an even-sunflower-free family on `Fin n` attaining cardinality
`fEvenWithEmpty n`. -/
theorem exists_card_eq_fEvenWithEmpty (n : ℕ) :
    ∃ ℱ : Finset (Finset (Fin n)), IsEvenSunflowerFree ℱ ∧ #ℱ = fEvenWithEmpty n := by
  let S := @Finset.filter _ (IsEvenSunflowerFree (α := Fin n))
    (Classical.decPred _) (univ : Finset (Finset (Fin n))).powerset
  have hS_ne : S.Nonempty :=
    ⟨∅, mem_filter_classical.mpr ⟨empty_mem_powerset _, isEvenSunflowerFree_empty⟩⟩
  obtain ⟨ℱ, hℱ, hsup⟩ := exists_mem_eq_sup S hS_ne Finset.card
  exact ⟨ℱ, (mem_filter_classical.mp hℱ).2, hsup.symm.trans (fEvenWithEmpty_def n).symm⟩

/-- **Empty-Set Erratum for `f_even`**: when `∅` is permitted in the family, the maximum
cardinality `fEvenWithEmpty n` of an even-sunflower-free family on `Fin n` equals `n + 1` rather
than `n`. -/
theorem fEvenWithEmpty_eq (n : ℕ) : fEvenWithEmpty n = n + 1 := by
  refine le_antisymm ?_ ?_
  · rw [fEvenWithEmpty_le_iff]
    intro ℱ hfree
    have hle : #(ℱ.erase ∅) ≤ n := by
      have hcard := card_le_card_of_isEvenSunflowerFree (hfree.mono (erase_subset ∅ ℱ))
        fun A hA ↦ nonempty_iff_ne_empty.mpr (ne_of_mem_erase hA)
      simpa [Fintype.card_fin] using hcard
    have hpred : #ℱ ≤ #(ℱ.erase ∅) + 1 := by
      by_cases hem : (∅ : Finset (Fin n)) ∈ ℱ
      · rw [card_erase_add_one hem]
      · rw [erase_eq_of_notMem hem]; exact Nat.le_succ _
    exact hpred.trans (Nat.add_le_add_right hle 1)
  · obtain ⟨hfree, hcard⟩ := isEvenSunflowerFree_insert_empty_singletons (α := Fin n)
    rw [Fintype.card_fin] at hcard
    exact hcard.ge.trans (le_fEvenWithEmpty_of_isEvenSunflowerFree hfree)

/-- Every odd-sunflower-free family `ℱ` of nonempty subsets of `Fin n` satisfies `#ℱ ≤ fOdd n`. -/
theorem le_fOdd_of_isOddSunflowerFree {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsOddSunflowerFree ℱ) (hne : ∀ A ∈ ℱ, A.Nonempty) : #ℱ ≤ fOdd n := by
  rw [fOdd_def]
  exact le_sup (mem_filter_classical.mpr ⟨mem_powerset.mpr (subset_univ ℱ), hℱ, hne⟩)

/-- Upper-bound characterization of `fOdd`: `fOdd n ≤ m` iff every odd-sunflower-free family of
nonempty subsets of `Fin n` has cardinality at most `m`. -/
theorem fOdd_le_iff {n m : ℕ} :
    fOdd n ≤ m ↔
      ∀ ℱ : Finset (Finset (Fin n)),
        IsOddSunflowerFree ℱ → (∀ A ∈ ℱ, A.Nonempty) → #ℱ ≤ m := by
  rw [fOdd_def, sup_le_classical]
  exact ⟨fun h ℱ hfree hne ↦ h ℱ (mem_powerset.mpr (subset_univ ℱ)) ⟨hfree, hne⟩,
    fun h ℱ _ ⟨hfree, hne⟩ ↦ h ℱ hfree hne⟩

/-- There exists an odd-sunflower-free family of nonempty subsets of `Fin n` attaining cardinality
`fOdd n`. -/
theorem exists_card_eq_fOdd (n : ℕ) :
    ∃ ℱ : Finset (Finset (Fin n)),
      IsOddSunflowerFree ℱ ∧ (∀ A ∈ ℱ, A.Nonempty) ∧ #ℱ = fOdd n := by
  let S := @Finset.filter _ (fun ℱ : Finset (Finset (Fin n)) ↦
      IsOddSunflowerFree ℱ ∧ ∀ A ∈ ℱ, A.Nonempty)
    (Classical.decPred _) (univ : Finset (Finset (Fin n))).powerset
  have hS_ne : S.Nonempty := ⟨∅, mem_filter_classical.mpr
    ⟨empty_mem_powerset _, isOddSunflowerFree_empty, fun _ h ↦ absurd h (notMem_empty _)⟩⟩
  obtain ⟨ℱ, hℱ, hsup⟩ := exists_mem_eq_sup S hS_ne Finset.card
  obtain ⟨_, hfree, hne⟩ := mem_filter_classical.mp hℱ
  exact ⟨ℱ, hfree, hne, hsup.symm.trans (fOdd_def n).symm⟩

end ExtremalFunctions

/-! ### 2. Erdős–Rado sunflower bound and strict-`<` sharpness errata -/

section ErdosRadoBounds

/-- **Erdős–Rado Sunflower Bound**: for `3 ≤ r`, if every member `A ∈ ℱ` satisfies `#A ≤ w` and `ℱ`
contains no `r`-sunflower (`IsRSunflowerOf r`), then `#ℱ ≤ w ! * (r - 1) ^ w`. -/
theorem card_le_factorial_mul_pow_of_not_isRSunflowerOf {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} {w r : ℕ} (hr : 3 ≤ r) (hw : ∀ A ∈ ℱ, #A ≤ w)
    (hno : ∀ 𝒮 ⊆ ℱ, ¬ IsRSunflowerOf r 𝒮) :
    #ℱ ≤ w ! * (r - 1) ^ w := by
  by_contra! hlt
  rw [Nat.mul_comm] at hlt
  obtain ⟨𝒮, h𝒮, hcard, hsf⟩ := exists_sunflower_of_card_lt hw hlt
  exact hno 𝒮 h𝒮 ((isRSunflowerOf_iff r 𝒮).mpr ⟨hcard, hr, hsf⟩)

/-- **Strict-`<` Erdős–Rado Erratum (`w = 0`)**: on the `[Nontrivial]` carrier `Fin 2`, `{∅}` has
members of size `≤ 0`, contains no `IsRSunflowerOf r` for any `3 ≤ r`, and attains equality
`#ℱ = 0 ! * (r - 1) ^ 0 = 1`, refuting strict `<`. -/
theorem exists_counterexample_erdos_rado_strict_zero {r : ℕ} (hr : 3 ≤ r) :
    Nontrivial (Fin 2) ∧
      ∃ ℱ : Finset (Finset (Fin 2)),
        (∀ A ∈ ℱ, #A ≤ 0) ∧
        (∀ 𝒮 ⊆ ℱ, ¬ IsRSunflowerOf r 𝒮) ∧
        #ℱ = 0 ! * (r - 1) ^ 0 ∧
        ¬ (#ℱ < 0 ! * (r - 1) ^ 0) := by
  refine ⟨inferInstance, {∅}, fun A hA ↦ ?_, fun 𝒮 h𝒮 hRS ↦ ?_, by simp, by simp⟩
  · rw [mem_singleton.mp hA, card_empty]
  · have hle : #𝒮 ≤ 1 := (card_le_card h𝒮).trans_eq (card_singleton _)
    have hcard : #𝒮 = r := ((isRSunflowerOf_iff r 𝒮).mp hRS).1
    omega

/-- **Strict-`<` Erdős–Rado Erratum (`w = 1`)**: for every `3 ≤ r`,
`partiteTransversalFamily 1 (r - 1)` on the `[Nontrivial]` carrier `Fin 1 × Fin (r - 1)` consists
of nonempty sets of size `≤ 1`, contains no `IsRSunflowerOf r`, and attains equality
`#ℱ = 1 ! * (r - 1) ^ 1 = r - 1`, refuting strict `<`. -/
theorem exists_counterexample_erdos_rado_strict_one {r : ℕ} (hr : 3 ≤ r) :
    Nontrivial (Fin 1 × Fin (r - 1)) ∧
      ∃ ℱ : Finset (Finset (Fin 1 × Fin (r - 1))),
        (∀ A ∈ ℱ, A.Nonempty ∧ #A ≤ 1) ∧
        (∀ 𝒮 ⊆ ℱ, ¬ IsRSunflowerOf r 𝒮) ∧
        #ℱ = 1 ! * (r - 1) ^ 1 ∧
        ¬ (#ℱ < 1 ! * (r - 1) ^ 1) := by
  have hnt : Nontrivial (Fin 1 × Fin (r - 1)) :=
    ⟨⟨(0, ⟨0, by omega⟩), (0, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩⟩
  refine ⟨hnt, partiteTransversalFamily 1 (r - 1), fun A hA ↦ ?_, fun 𝒮 h𝒮 hRS ↦ ?_, ?_, ?_⟩
  · have hc : #A = 1 := sized_partiteTransversalFamily 1 (r - 1) hA
    exact ⟨card_pos.mp (hc.symm ▸ Nat.zero_lt_one), hc.le⟩
  · have hno := not_exists_sunflower_partiteTransversalFamily (k := 1) (m := r - 1) le_rfl
    have hcard : #𝒮 = (r - 1) + 1 := by
      have h1 : #𝒮 = r := ((isRSunflowerOf_iff r 𝒮).mp hRS).1
      omega
    exact hno ⟨𝒮, h𝒮, hcard, ((isRSunflowerOf_iff r 𝒮).mp hRS).2.2⟩
  · simp [card_partiteTransversalFamily]
  · simp [card_partiteTransversalFamily]

end ErdosRadoBounds

/-! ### 3. Odd-sunflower-free bridges to `1`-temperateness and nonemptiness errata -/

section OddSunflowerBridges

private lemma sum_zmodIndicator_apply {α : Type*} [DecidableEq α] (𝒮 : Finset (Finset α)) (x : α) :
    (∑ A ∈ 𝒮, zmodIndicator A x) = ((𝒮.filter (x ∈ ·)).card : ZMod 2) := by
  simp only [zmodIndicator_apply, sum_boole]

private lemma sum_zmodIndicator_eq_zero_iff {α : Type*} [DecidableEq α] (𝒮 : Finset (Finset α)) :
    (∑ A ∈ 𝒮, zmodIndicator A) = 0 ↔ ∀ x : α, Even (𝒮.filter (x ∈ ·)).card := by
  rw [funext_iff]
  refine forall_congr' fun x ↦ ?_
  rw [Finset.sum_apply, Pi.zero_apply, sum_zmodIndicator_apply, ZMod.natCast_eq_zero_iff_even]

private lemma zmod_two_eq_one_of_ne_zero {z : ZMod 2} (hz : z ≠ 0) : z = 1 := by
  revert z hz; decide

private lemma linearIndependent_zmodTwo_of_sum_ne_zero {α V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {ℱ : Finset (Finset α)} (v : Finset α → V)
    (hno : ∀ 𝒮 ⊆ ℱ, 𝒮.Nonempty → (∑ A ∈ 𝒮, v A) ≠ 0) :
    LinearIndependent (ZMod 2) (fun A : ↥ℱ ↦ v A.1) := by
  classical
  rw [linearIndependent_iff']
  intro t c hsum A hA
  by_contra hcA
  let t' : Finset ↥ℱ := t.filter fun B ↦ c B ≠ 0
  let 𝒮 : Finset (Finset α) := t'.image Subtype.val
  have hsum_t' : ∑ B ∈ t', v B.1 = 0 := by
    rw [← hsum]
    calc ∑ B ∈ t', v B.1
        = ∑ B ∈ t', c B • v B.1 :=
            sum_congr rfl fun B hB ↦ by
              rw [zmod_two_eq_one_of_ne_zero (mem_filter.mp hB).2, one_smul]
      _ = ∑ B ∈ t, c B • v B.1 :=
            sum_subset (filter_subset _ t) fun B hBt hBn ↦ by
              have hcz : c B = 0 := by_contra fun hnz ↦ hBn (mem_filter.mpr ⟨hBt, hnz⟩)
              rw [hcz, zero_smul]
  have hbi : ∑ B ∈ 𝒮, v B = ∑ B ∈ t', v B.1 :=
    sum_image fun _ _ _ _ hxy ↦ Subtype.ext hxy
  exact hno 𝒮 (fun B hB ↦ by obtain ⟨C, _, rfl⟩ := mem_image.mp hB; exact C.2)
    ⟨A.1, mem_image_of_mem _ (mem_filter.mpr ⟨hA, hcA⟩)⟩ (hbi.trans hsum_t')

private lemma card_ge_three_of_sum_zmodIndicator_eq_zero {α : Type*} [DecidableEq α]
    {𝒮 : Finset (Finset α)} (hne : 𝒮.Nonempty) (hnonempty : ∀ S ∈ 𝒮, S.Nonempty)
    (hsum : (∑ S ∈ 𝒮, zmodIndicator S) = 0) : 3 ≤ #𝒮 := by
  rw [sum_zmodIndicator_eq_zero_iff] at hsum
  by_contra! hlt
  have hle : #𝒮 ≤ 2 := by omega
  rcases Nat.lt_or_eq_of_le hle with hlt2 | h2
  · have hpos : 0 < #𝒮 := card_pos.mpr hne
    obtain ⟨A, rfl⟩ := card_eq_one.mp (by omega : #𝒮 = 1)
    obtain ⟨x, hx⟩ := hnonempty A (mem_singleton_self A)
    have hev := hsum x
    simp only [filter_singleton, hx, ↓reduceIte, card_singleton] at hev
    exact Nat.not_even_one hev
  · obtain ⟨A, B, hAB, rfl⟩ := card_eq_two.mp h2
    have hdiff : (symmDiff A B).Nonempty :=
      nonempty_iff_ne_empty.mpr (symmDiff_eq_empty.not.mpr hAB)
    obtain ⟨x, hx⟩ := hdiff
    have hev := hsum x
    rcases mem_symmDiff.mp hx with ⟨hxA, hxB⟩ | ⟨hxB, hxA⟩ <;>
      · simp [filter_insert, filter_singleton, hxA, hxB] at hev

/-- If `ℱ` is odd-sunflower-free and every member of `ℱ` is nonempty, then for every `A ∈ ℱ`,
the downward inclusion degree satisfies `layerSubDeg ℱ A ≤ #A` (sharper by `1` than the general
`1`-temperate bound). -/
theorem layerSubDeg_le_card_of_isOddSunflowerFree {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (hℱ : IsOddSunflowerFree ℱ) (hne : ∀ B ∈ ℱ, B.Nonempty)
    {A : Finset α} (hA : A ∈ ℱ) :
    layerSubDeg ℱ A ≤ #A := by
  let 𝒢 : Finset (Finset α) := ℱ.filter (· ⊆ A)
  have h𝒢_sub : 𝒢 ⊆ ℱ := filter_subset _ ℱ
  let vec : Finset α → (↥A → ZMod 2) := fun B x ↦ zmodIndicator B x.1
  have hli : LinearIndependent (ZMod 2) (fun B : ↥𝒢 ↦ vec B.1) := by
    refine linearIndependent_zmodTwo_of_sum_ne_zero vec fun 𝒮 h𝒮_sub_𝒢 h𝒮_ne hsum ↦ ?_
    have h𝒮_sub_ℱ : 𝒮 ⊆ ℱ := h𝒮_sub_𝒢.trans h𝒢_sub
    have hsum_𝒮 : (∑ B ∈ 𝒮, zmodIndicator B) = 0 := by
      ext x
      rw [Finset.sum_apply, Pi.zero_apply]
      by_cases hxA : x ∈ A
      · have heval := congr_fun hsum ⟨x, hxA⟩
        simpa [vec] using heval
      · rw [sum_zmodIndicator_apply, ZMod.natCast_eq_zero_iff_even]
        have h0 : (𝒮.filter (x ∈ ·)).card = 0 := by
          rw [Finset.card_eq_zero, filter_eq_empty_iff]
          intro B hB hxB
          exact hxA ((mem_filter.mp (h𝒮_sub_𝒢 hB)).2 hxB)
        rw [h0]; exact Even.zero
    have h3 : 3 ≤ #𝒮 :=
      card_ge_three_of_sum_zmodIndicator_eq_zero h𝒮_ne (fun B hB ↦ hne B (h𝒮_sub_ℱ hB)) hsum_𝒮
    have hev : ∀ x : α, Even (𝒮.filter (x ∈ ·)).card :=
      (sum_zmodIndicator_eq_zero_iff 𝒮).mp hsum_𝒮
    by_cases hA𝒮 : A ∈ 𝒮
    · refine hℱ (𝒮.erase A) ((erase_subset _ _).trans h𝒮_sub_ℱ) ⟨?_, ?_, fun x ↦ ?_⟩
      · rw [card_erase_of_mem hA𝒮]; omega
      · exact fun B hB ↦ hne B (h𝒮_sub_ℱ (mem_of_mem_erase hB))
      · by_cases hxA : x ∈ A
        · right
          have hcard_eq : (𝒮.filter (x ∈ ·)).card = ((𝒮.erase A).filter (x ∈ ·)).card + 1 := by
            rw [filter_erase, card_erase_of_mem (mem_filter.mpr ⟨hA𝒮, hxA⟩)]
            have hpos : 0 < (𝒮.filter (x ∈ ·)).card :=
              card_pos.mpr ⟨A, mem_filter.mpr ⟨hA𝒮, hxA⟩⟩
            omega
          obtain ⟨k, hk⟩ := hev x
          exact ⟨k - 1, by omega⟩
        · left
          rw [Finset.card_eq_zero, filter_eq_empty_iff]
          intro B hB hxB
          exact hxA ((mem_filter.mp (h𝒮_sub_𝒢 (mem_of_mem_erase hB))).2 hxB)
    · refine hℱ (insert A 𝒮) (insert_subset hA h𝒮_sub_ℱ) ⟨?_, ?_, fun x ↦ ?_⟩
      · rw [card_insert_of_notMem hA𝒮]; omega
      · intro B hB
        rcases mem_insert.mp hB with hBA | hB
        · rw [hBA]; exact hne A hA
        · exact hne B (h𝒮_sub_ℱ hB)
      · by_cases hxA : x ∈ A
        · right
          simp only [filter_insert, hxA, ↓reduceIte]
          have hnot : A ∉ 𝒮.filter (x ∈ ·) := fun h ↦ hA𝒮 (mem_filter.mp h).1
          rw [card_insert_of_notMem hnot]
          exact (hev x).add_one
        · left
          rw [Finset.card_eq_zero, filter_eq_empty_iff]
          intro B hB hxB
          rcases mem_insert.mp hB with rfl | hB
          · exact hxA hxB
          · exact hxA ((mem_filter.mp (h𝒮_sub_𝒢 hB)).2 hxB)
  have hcard := hli.fintype_card_le_finrank
  simpa [Fintype.card_coe, Module.finrank_fintype_fun_eq_card, layerSubDeg_def, 𝒢] using hcard

/-- **Unconditional Temperate Degree Bound**: for any odd-sunflower-free family `ℱ` (without
requiring `∅ ∉ ℱ`) and any `A ∈ ℱ`, `layerSubDeg ℱ A ≤ #A + 1`. -/
theorem layerSubDeg_le_card_add_one_of_isOddSunflowerFree {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (hℱ : IsOddSunflowerFree ℱ) {A : Finset α} (hA : A ∈ ℱ) :
    layerSubDeg ℱ A ≤ #A + 1 := by
  by_cases hAe : A = ∅
  · subst hAe
    have hsub : ℱ.filter (· ⊆ (∅ : Finset α)) ⊆ {∅} := fun B hB ↦ by
      rw [mem_singleton, ← subset_empty]; exact (mem_filter.mp hB).2
    calc layerSubDeg ℱ (∅ : Finset α)
        = (ℱ.filter (· ⊆ (∅ : Finset α))).card := layerSubDeg_def ℱ ∅
      _ ≤ ({(∅ : Finset α)} : Finset (Finset α)).card := card_le_card hsub
      _ = #(∅ : Finset α) + 1 := by simp
  · let ℱ' : Finset (Finset α) := ℱ.erase ∅
    have hdeg' : layerSubDeg ℱ' A ≤ #A := layerSubDeg_le_card_of_isOddSunflowerFree
      (hℱ.mono (erase_subset _ _)) (fun B hB ↦ nonempty_iff_ne_empty.mpr (ne_of_mem_erase hB))
      (mem_erase.mpr ⟨hAe, hA⟩)
    have hsub : ℱ.filter (· ⊆ A) ⊆ insert ∅ (ℱ'.filter (· ⊆ A)) := fun B hB ↦ by
      obtain ⟨hBℱ, hBA⟩ := mem_filter.mp hB
      by_cases hBe : B = ∅
      · exact hBe ▸ mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hBe, hBℱ⟩, hBA⟩)
    calc layerSubDeg ℱ A
        = (ℱ.filter (· ⊆ A)).card := layerSubDeg_def ℱ A
      _ ≤ (insert ∅ (ℱ'.filter (· ⊆ A))).card := card_le_card hsub
      _ ≤ (ℱ'.filter (· ⊆ A)).card + 1 := card_insert_le _ _
      _ = layerSubDeg ℱ' A + 1 := by rw [layerSubDeg_def]
      _ ≤ #A + 1 := Nat.add_le_add_right hdeg' 1

/-- **Odd-Sunflower-Free Implies Temperate**: every odd-sunflower-free family `ℱ` (even permitting
`∅ ∈ ℱ`) is `t`-temperate for every `1 ≤ t`. -/
theorem isTemperate_of_isOddSunflowerFree {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (hℱ : IsOddSunflowerFree ℱ) {t : ℕ} (ht : 1 ≤ t) :
    IsTemperate ℱ t :=
  (isTemperate_one_iff.mpr fun _ hA ↦
    layerSubDeg_le_card_add_one_of_isOddSunflowerFree hℱ hA).mono ht

/-- **Odd-Sunflower-Free Properties**: every odd-sunflower-free family `ℱ` of nonempty sets contains
no classical `r`-sunflower (`r ≥ 3`), is `Set.Intersecting`, and is `1`-temperate. -/
theorem isOddSunflowerFree_properties {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}
    (hℱ : IsOddSunflowerFree ℱ) (hne : ∀ A ∈ ℱ, A.Nonempty) :
    (∀ 𝒮 ⊆ ℱ, ¬ IsRSunflower 𝒮) ∧
      (ℱ : Set (Finset α)).Intersecting ∧
      IsTemperate ℱ 1 :=
  ⟨not_isRSunflower_of_isOddSunflowerFree hℱ,
    intersecting_of_isOddSunflowerFree hℱ hne,
    isTemperate_of_isOddSunflowerFree hℱ le_rfl⟩

/-- `[Nontrivial]` `Fin 2` witness illustrating the `∅`-allowed regime: `{∅, {0}}` is
unconditionally `IsOddSunflowerFree` and `IsTemperate _ 1`, yet attains equality
`layerSubDeg {∅, {0}} {0} = #{0} + 1` (refuting the sharper bound `layerSubDeg ℱ A ≤ #A` that
holds when `∅ ∉ ℱ`). -/
theorem isOddSunflowerFree_empty_allowed_witness :
    Nontrivial (Fin 2) ∧
      ∃ (ℱ : Finset (Finset (Fin 2))) (A : Finset (Fin 2)),
        IsOddSunflowerFree ℱ ∧ IsTemperate ℱ 1 ∧ A ∈ ℱ ∧ layerSubDeg ℱ A = #A + 1 := by
  have hfree : IsOddSunflowerFree ({∅, {0}} : Finset (Finset (Fin 2))) :=
    (isOddSunflowerFree_singleton ({0} : Finset (Fin 2))).insert_empty
  refine ⟨inferInstance, {∅, {0}}, {0}, hfree,
    isTemperate_of_isOddSunflowerFree hfree le_rfl, by simp, ?_⟩
  rw [layerSubDeg_def]
  decide

/-- `[Nontrivial]` `Fin 2` nonemptiness-errata witness for lines 171 and 188 of `main.tex`:
`{∅, {0}, {1}}` is a `3`-sunflower yet not an odd-sunflower, and `{∅, {0}}` is odd-sunflower-free
yet not `Set.Intersecting`. -/
theorem exists_counterexample_empty_oddSunflower_bridges :
    Nontrivial (Fin 2) ∧
      (∃ 𝒮 : Finset (Finset (Fin 2)),
        IsRSunflowerOf 3 𝒮 ∧ IsRSunflower 𝒮 ∧ ¬ IsOddSunflower 𝒮) ∧
      (∃ ℱ : Finset (Finset (Fin 2)),
        IsOddSunflowerFree ℱ ∧ ¬ (ℱ : Set (Finset (Fin 2))).Intersecting) := by
  obtain ⟨hnt, h3, hrs, hno_odd⟩ := isRSunflowerOf_three_empty_witness_fin_two
  obtain ⟨_, hfree, hno_int⟩ := isOddSunflowerFree_not_intersecting_witness_fin_two
  exact ⟨hnt, ⟨{∅, {0}, {1}}, h3, hrs, hno_odd⟩, ⟨{∅, {0}}, hfree, hno_int⟩⟩

end OddSunflowerBridges

/-! ### 4. Frankl–Pach–Pálvölgyi lower bounds and small-`n` refutation -/

section LowerBoundsAndSmallN

/-- **Triangle-Product Lower Bound**: for every `1 ≤ n`, `3 ^ (n / 3) ≤ fOdd n`. -/
theorem pow_div_three_le_fOdd {n : ℕ} (hn : 1 ≤ n) : 3 ^ (n / 3) ≤ fOdd n := by
  obtain ⟨ℱ, hfree, hne, hle⟩ := exists_isOddSunflowerFree_pow_div_three_le hn
  exact hle.trans (le_fOdd_of_isOddSunflowerFree hfree hne)

/-- At `n = 4`, `fOdd 4` strictly exceeds `1.502 ^ 4` via the `6`-set witness on `Fin 4`. -/
theorem fOdd_four_gt_fpp_const : ((1502 : ℚ) / 1000) ^ 4 < (fOdd 4 : ℚ) := by
  obtain ⟨_, ℱ, hfree, hne, _, hgt⟩ := oddSfWitnessFour
  exact hgt.trans_le (Nat.cast_le.mpr (le_fOdd_of_isOddSunflowerFree hfree hne))

/-- **Asymptotic Frankl–Pach–Pálvölgyi Lower Bound**: for all sufficiently large `n`,
`((1502 : ℚ) / 1000) ^ n < (fOdd n : ℚ)`. -/
theorem fOdd_gt_fpp_const_eventually :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ((1502 : ℚ) / 1000) ^ n < (fOdd n : ℚ) := by
  obtain ⟨N₀, hN₀⟩ := exists_isOddSunflowerFree_gt_fpp_const_eventually
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨ℱ, hfree, hne, hgt⟩ := hN₀ n hn
  exact hgt.trans_le (Nat.cast_le.mpr (le_fOdd_of_isOddSunflowerFree hfree hne))

/-- Exact value `fOdd 0 = 0`. -/
theorem fOdd_zero : fOdd 0 = 0 := by
  refine le_antisymm ?_ (Nat.zero_le _)
  rw [fOdd_le_iff]
  exact fun ℱ _ hne ↦ (card_le_of_isOddSunflowerFree_fin_zero hne).le

/-- Exact value `fOdd 1 = 1`. -/
theorem fOdd_one : fOdd 1 = 1 := by
  refine le_antisymm ?_ ?_
  · rw [fOdd_le_iff]
    exact fun ℱ _ hne ↦ card_le_of_isOddSunflowerFree_fin_one hne
  · simpa using pow_div_three_le_fOdd (n := 1) le_rfl

/-- Exact value `fOdd 2 = 2`. -/
theorem fOdd_two : fOdd 2 = 2 := by
  refine le_antisymm ?_ ?_
  · rw [fOdd_le_iff]
    exact fun ℱ hfree hne ↦ card_le_of_isOddSunflowerFree_fin_two hfree hne
  · let ℱ₂ : Finset (Finset (Fin 2)) := {{0}, {0, 1}}
    have hfree : IsOddSunflowerFree ℱ₂ := by
      rw [isOddSunflowerFree_iff]
      intro 𝒪 h𝒪 hOdd
      have hOdd' := (isOddSunflower_iff 𝒪).mp hOdd
      have hcard2 : #𝒪 ≤ 2 := (card_le_card h𝒪).trans (by decide)
      have hEq : 𝒪 = ℱ₂ := eq_of_subset_of_card_le h𝒪 (by rw [show #ℱ₂ = 2 by decide]; omega)
      subst hEq
      have hdeg : (ℱ₂.filter (0 ∈ ·)).card = 2 := by decide
      have h0 := hOdd'.2.2 0
      rw [hdeg] at h0
      rcases h0 with h0 | h0
      · omega
      · exact (by decide : ¬ Odd 2) h0
    have hne : ∀ A ∈ ℱ₂, A.Nonempty := by decide
    have hcard : #ℱ₂ = 2 := by decide
    exact hcard.ge.trans (le_fOdd_of_isOddSunflowerFree hfree hne)

/-- Exact value `fOdd 3 = 3`. -/
theorem fOdd_three : fOdd 3 = 3 := by
  refine le_antisymm ?_ ?_
  · rw [fOdd_le_iff]
    exact fun ℱ hfree hne ↦ card_le_of_isOddSunflowerFree_fin_three hfree hne
  · simpa using pow_div_three_le_fOdd (n := 3) (by decide)

/-- **Small-`n` Erratum for Frankl–Pach–Pálvölgyi (`lines 181–183`)**: for every `n ≤ 3`,
`fOdd n < (1.502 : ℚ) ^ n`, refuting the unconditional inequality `f_odd(n) > 1.502 ^ n`. -/
theorem fOdd_lt_fpp_const_of_le_three {n : ℕ} (hn : n ≤ 3) :
    (fOdd n : ℚ) < ((1502 : ℚ) / 1000) ^ n := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl
  · rw [fOdd_zero]; norm_num
  · rw [fOdd_one]; norm_num
  · rw [fOdd_two]; norm_num
  · rw [fOdd_three]; norm_num

end LowerBoundsAndSmallN

/-! ### 5. Bubbling-up lemma and sharpness witnesses -/

section BubblingUp

/-- **Bubbling-Up Lemma**: if `ℱ` is `1`-temperate, `C ⊂ B ⊂ A`,
`A ∈ ℱ`, `C ∈ ℱ`, `B ∉ ℱ`, and `#B = #A - 1`, then `(insert B ℱ).erase C` is `1`-temperate.
The strict chain `C ⊂ B ⊂ A` guarantees `2 ≤ #A`, avoiding clamping in `#A - 1`. -/
theorem bubblingUp_pred {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}
    (hℱ : IsTemperate ℱ 1) {A B C : Finset α} (hCB : C ⊂ B) (hBA : B ⊂ A) (hA : A ∈ ℱ)
    (hC : C ∈ ℱ) (hB : B ∉ ℱ) (hcard : #B = #A - 1) :
    IsTemperate ((insert B ℱ).erase C) 1 := by
  have hlt1 : #C < #B := card_lt_card hCB
  have hlt2 : #B < #A := card_lt_card hBA
  have hcard_succ : #B + 1 = #A := by omega
  rw [isTemperate_one_iff] at hℱ ⊢
  set ℱ' := (insert B ℱ).erase C
  have hBC_ne : B ≠ C := hCB.ne'
  have hCA_ne : C ≠ A := (hCB.trans hBA).ne
  have hB_mem' : B ∈ ℱ' := mem_erase.mpr ⟨hBC_ne, mem_insert_self B ℱ⟩
  intro D hD
  by_cases hDB : D = B
  · rw [hDB, layerSubDeg_def]
    have hA_deg : (ℱ.filter (· ⊆ A)).card ≤ #A + 1 := by simpa [layerSubDeg_def] using hℱ A hA
    let S := (ℱ'.filter (· ⊆ B)).erase B
    have hB_in_filt : B ∈ ℱ'.filter (· ⊆ B) := mem_filter.mpr ⟨hB_mem', Subset.rfl⟩
    have hcard_split : (ℱ'.filter (· ⊆ B)).card = #S + 1 :=
      (card_erase_add_one hB_in_filt).symm
    have hS_sub : S ⊆ ((ℱ.filter (· ⊆ A)).erase C).erase A := by
      intro E hE
      rw [mem_erase] at hE
      obtain ⟨hEB, hEf⟩ := hE
      rw [mem_filter] at hEf
      have hE_mem : E ∈ (insert B ℱ).erase C := hEf.1
      rw [mem_erase, mem_insert] at hE_mem
      have hEℱ : E ∈ ℱ := hE_mem.2.resolve_left hEB
      have hEA_ne : E ≠ A := fun heq ↦ hBA.not_subset (heq ▸ hEf.2)
      exact mem_erase.mpr ⟨hEA_ne, mem_erase.mpr ⟨hE_mem.1, mem_filter.mpr ⟨hEℱ,
        hEf.2.trans hBA.subset⟩⟩⟩
    have hC_in_A : C ∈ ℱ.filter (· ⊆ A) :=
      mem_filter.mpr ⟨hC, (hCB.trans hBA).subset⟩
    have hA_in_eraseC : A ∈ (ℱ.filter (· ⊆ A)).erase C :=
      mem_erase.mpr ⟨hCA_ne.symm, mem_filter.mpr ⟨hA, Subset.rfl⟩⟩
    have hS_le : #S + 2 ≤ (ℱ.filter (· ⊆ A)).card := by
      calc #S + 2
          ≤ #(((ℱ.filter (· ⊆ A)).erase C).erase A) + 2 :=
            Nat.add_le_add_right (card_le_card hS_sub) 2
        _ = #((ℱ.filter (· ⊆ A)).erase C) + 1 := by
            rw [Nat.add_succ, card_erase_add_one hA_in_eraseC]
        _ = (ℱ.filter (· ⊆ A)).card := card_erase_add_one hC_in_A
    omega
  · have hD_mem : D ∈ (insert B ℱ).erase C := hD
    rw [mem_erase, mem_insert] at hD_mem
    have hDℱ : D ∈ ℱ := hD_mem.2.resolve_left hDB
    have hD_deg : (ℱ.filter (· ⊆ D)).card ≤ #D + 1 := by simpa [layerSubDeg_def] using hℱ D hDℱ
    rw [layerSubDeg_def]
    by_cases hBD : B ⊆ D
    · have hC_in : C ∈ ℱ.filter (· ⊆ D) := mem_filter.mpr ⟨hC, hCB.subset.trans hBD⟩
      have hB_not : B ∉ (ℱ.filter (· ⊆ D)).erase C := fun h ↦
        hB (mem_filter.mp (mem_of_mem_erase h)).1
      have hfilt_eq : ℱ'.filter (· ⊆ D) = insert B ((ℱ.filter (· ⊆ D)).erase C) := by
        ext E
        simp only [ℱ', mem_filter, mem_erase, mem_insert]
        constructor
        · rintro ⟨⟨hEC, rfl | hEℱ⟩, hED⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hEC, hEℱ, hED⟩
        · rintro (rfl | ⟨hEC, hEℱ, hED⟩)
          · exact ⟨⟨hBC_ne, Or.inl rfl⟩, hBD⟩
          · exact ⟨⟨hEC, Or.inr hEℱ⟩, hED⟩
      calc (ℱ'.filter (· ⊆ D)).card
          = (insert B ((ℱ.filter (· ⊆ D)).erase C)).card := by rw [hfilt_eq]
        _ = #((ℱ.filter (· ⊆ D)).erase C) + 1 := card_insert_of_notMem hB_not
        _ = (ℱ.filter (· ⊆ D)).card := card_erase_add_one hC_in
        _ ≤ #D + 1 := hD_deg
    · have hsub : ℱ'.filter (· ⊆ D) ⊆ ℱ.filter (· ⊆ D) := by
        intro E hE
        rw [mem_filter] at hE ⊢
        have hE_mem : E ∈ (insert B ℱ).erase C := hE.1
        rw [mem_erase, mem_insert] at hE_mem
        refine ⟨hE_mem.2.resolve_left ?_, hE.2⟩
        rintro rfl
        exact hBD hE.2
      exact (card_le_card hsub).trans hD_deg

/-- `[Nontrivial]` `Fin 3` positive witness exercising `bubblingUp_pred`:
in `ℱ = {∅, {0}, {1}, {0, 1, 2}}`, bubbling `∅` up to `{0, 1}` yields a `1`-temperate family. -/
theorem bubblingUp_pred_witness_fin_three :
    Nontrivial (Fin 3) ∧
      ∃ (ℱ : Finset (Finset (Fin 3))) (A B C : Finset (Fin 3)),
        IsTemperate ℱ 1 ∧ C ⊂ B ∧ B ⊂ A ∧ A ∈ ℱ ∧ C ∈ ℱ ∧ B ∉ ℱ ∧
          #B = #A - 1 ∧ IsTemperate ((insert B ℱ).erase C) 1 := by
  let ℱ : Finset (Finset (Fin 3)) := {∅, {0}, {1}, {0, 1, 2}}
  have hℱ : IsTemperate ℱ 1 := by rw [isTemperate_iff_card_filter]; decide
  have hCB : (∅ : Finset (Fin 3)) ⊂ {0, 1} := by decide
  have hBA : ({0, 1} : Finset (Fin 3)) ⊂ {0, 1, 2} := by decide
  have hA : ({0, 1, 2} : Finset (Fin 3)) ∈ ℱ := by decide
  have hC : (∅ : Finset (Fin 3)) ∈ ℱ := by decide
  have hB : ({0, 1} : Finset (Fin 3)) ∉ ℱ := by decide
  have hcard : #({0, 1} : Finset (Fin 3)) = #({0, 1, 2} : Finset (Fin 3)) - 1 := by decide
  exact ⟨inferInstance, ℱ, {0, 1, 2}, {0, 1}, ∅, hℱ, hCB, hBA, hA, hC, hB, hcard,
    bubblingUp_pred hℱ hCB hBA hA hC hB hcard⟩

/-- `[Nontrivial]` `Fin 4` sharpness witness showing `C ⊂ B` cannot be weakened to `C ⊂ A` in
`bubblingUp_pred`: for `ℱ = {{0}, {1}, {2}, {3}, {0, 1, 3}, {0, 1, 2}}`, `A = {0, 1, 2}`,
`B = {0, 1}`, and `C = {2}`, all other hypotheses hold while `{0, 1, 3}` gains subset `{0, 1}`
without losing `{2}`, breaking `1`-temperateness. -/
theorem not_bubblingUp_without_ssubset_witness_fin_four :
    Nontrivial (Fin 4) ∧
      ∃ (ℱ : Finset (Finset (Fin 4))) (A B C : Finset (Fin 4)),
        IsTemperate ℱ 1 ∧ C ⊂ A ∧ B ⊂ A ∧ A ∈ ℱ ∧ C ∈ ℱ ∧ B ∉ ℱ ∧
          #B = #A - 1 ∧ ¬ C ⊂ B ∧ ¬ IsTemperate ((insert B ℱ).erase C) 1 := by
  let ℱ : Finset (Finset (Fin 4)) := {{0}, {1}, {2}, {3}, {0, 1, 3}, {0, 1, 2}}
  have hℱ : IsTemperate ℱ 1 := by rw [isTemperate_iff_card_filter]; decide
  refine ⟨inferInstance, ℱ, {0, 1, 2}, {0, 1}, {2}, hℱ,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rw [isTemperate_iff_card_filter]
  decide

/-- `[Nontrivial]` `Fin 5` sharpness witness showing `#B = #A - 1` cannot be omitted in
`bubblingUp_pred`: for `ℱ = {∅, {0}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2, 3, 4}}`,
`A = {0, 1, 2, 3, 4}`, `B = {0, 1, 2}`, and `C = ∅`, all other hypotheses hold while `B` has `5`
subsets in `(insert B ℱ).erase C`, breaking `1`-temperateness. -/
theorem not_bubblingUp_without_card_pred_witness_fin_five :
    Nontrivial (Fin 5) ∧
      ∃ (ℱ : Finset (Finset (Fin 5))) (A B C : Finset (Fin 5)),
        IsTemperate ℱ 1 ∧ C ⊂ B ∧ B ⊂ A ∧ A ∈ ℱ ∧ C ∈ ℱ ∧ B ∉ ℱ ∧
          #B ≠ #A - 1 ∧ ¬ IsTemperate ((insert B ℱ).erase C) 1 := by
  let ℱ : Finset (Finset (Fin 5)) := {∅, {0}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2, 3, 4}}
  have hℱ : IsTemperate ℱ 1 := by rw [isTemperate_iff_card_filter]; decide
  refine ⟨inferInstance, ℱ, {0, 1, 2, 3, 4}, {0, 1, 2}, ∅, hℱ,
    by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rw [isTemperate_iff_card_filter]
  decide

end BubblingUp

end Papers.arxiv_2406_18437
