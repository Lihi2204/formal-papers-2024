module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Li, "Letter frequency vs factor
   frequency in pure morphic words", arXiv:2405.18696, https://arxiv.org/abs/2405.18696, DOI:
   https://doi.org/10.1016/j.aam.2024.102834. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.FactorFrequency
public import Papers.arxiv_2405_18696.EventualPolynomials
public import Papers.arxiv_2405_18696.SubexponentialSCC

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Polynomial Stability and Rank Induction

This module defines polynomial stability (`IsPolyStable`) for sequences of finite words and proves
its closure properties and the reachability-rank induction step for iterates of a pure morphic
endomorphism whose unbounded letters all have factor frequency `0`, supporting the $\alpha = 1$
regime of Theorem 1 of Shuo Li, *Letter frequency vs factor frequency in pure morphic words*
(`factorfrequency.tex`, `arXiv:2405.18696`).

## Main declarations

* `IsPolyStable`, `isPolyStable_def`, `isPolyStable_iff`: predicate asserting that a word sequence
  is either eventually constant or has diverging lengths, eventually stabilized prefix and suffix
  of length `v.length`, and eventually polynomial lengths and `v`-occurrence counts of common
  degree.
* `isPolyStable_const`, `isPolyStable_of_shift`, `isPolyStable_poly`, `isPolyStable_append`,
  `isPolyStable_list_flatMap`: basic and structural closure lemmas for `IsPolyStable`.
* `isPolyStable_iterate_of_reach`: rank induction showing polynomial stability along arithmetic
  progressions `k ↦ (φ^[k * P + r] (FreeMonoid.of a)).toList` for reachable letters `a`.

## Source correspondence

* `factorfrequency.tex`:
  `isPolyStable_iterate_of_reach` establishes polynomial stability of iterated blocks by induction
  on reachability rank for the $\alpha = 1$ regime.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_18696

open Filter InfiniteWord

/-! ### 1. Boundary Occurrence-Count Helpers -/

section BoundaryOccurrenceHelpers

private lemma wordOccurrenceCount_append_split {A : Type*} [DecidableEq A] (v X Y : List A) :
    wordOccurrenceCount v (X ++ Y) =
      ((Finset.range (X ++ Y).length).filter fun i ↦
        i + v.length ≤ (X ++ Y).length ∧ ((X ++ Y).drop i).take v.length = v ∧
        i < X.length).card + wordOccurrenceCount v Y := by
  let S_lt := (Finset.range (X ++ Y).length).filter
    fun i ↦ i + v.length ≤ (X ++ Y).length ∧ ((X ++ Y).drop i).take v.length = v ∧ i < X.length
  let S_ge := (Finset.range (X ++ Y).length).filter
    fun i ↦ i + v.length ≤ (X ++ Y).length ∧ ((X ++ Y).drop i).take v.length = v ∧ X.length ≤ i
  have hdisj : Disjoint S_lt S_ge := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [S_lt, S_ge, Finset.mem_filter] at h1 h2; omega
  have hunion : ((Finset.range (X ++ Y).length).filter fun i ↦
      i + v.length ≤ (X ++ Y).length ∧ ((X ++ Y).drop i).take v.length = v) = S_lt ∪ S_ge := by
    ext i; simp only [S_lt, S_ge, Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ (lt_or_ge i X.length).elim
      (fun h ↦ Or.inl ⟨h1, h2, h3, h⟩) (fun h ↦ Or.inr ⟨h1, h2, h3, h⟩),
      by rintro (⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩) <;> exact ⟨h1, h2, h3⟩⟩
  have hS_ge : S_ge = ((Finset.range Y.length).filter
      fun j ↦ j + v.length ≤ Y.length ∧ (Y.drop j).take v.length = v).image (X.length + ·) := by
    ext i
    simp only [S_ge, Finset.mem_filter, Finset.mem_range, Finset.mem_image, List.length_append]
    constructor
    · rintro ⟨hi1, hi2, hi3, hi4⟩
      refine ⟨i - X.length, ⟨by omega, by omega, ?_⟩, by omega⟩
      rw [← hi3, show i = X.length + (i - X.length) by omega,
        List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _)]; simp
    · rintro ⟨j, ⟨hj1, hj2, hj3⟩, rfl⟩
      refine ⟨by omega, by omega, ?_, Nat.le_add_right _ _⟩
      rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _)]; simpa using hj3
  rw [wordOccurrenceCount_def, wordOccurrenceCount_def, hunion,
    Finset.card_union_of_disjoint hdisj, hS_ge,
    Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.add_left_cancel h)]

private lemma wordOccurrenceCount_append_eq_of_take_eq {A : Type*} [DecidableEq A]
    (v X Y₁ Y₂ : List A) (hY₁ : v.length ≤ Y₁.length) (hY₂ : v.length ≤ Y₂.length)
    (htake : Y₁.take v.length = Y₂.take v.length) :
    wordOccurrenceCount v (X ++ Y₁) + wordOccurrenceCount v Y₂ =
      wordOccurrenceCount v (X ++ Y₂) + wordOccurrenceCount v Y₁ := by
  have hlt_eq :
      ((Finset.range (X ++ Y₁).length).filter fun i ↦
        i + v.length ≤ (X ++ Y₁).length ∧ ((X ++ Y₁).drop i).take v.length = v ∧
        i < X.length) =
      ((Finset.range (X ++ Y₂).length).filter fun i ↦
        i + v.length ≤ (X ++ Y₂).length ∧ ((X ++ Y₂).drop i).take v.length = v ∧
        i < X.length) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, List.length_append]
    have hslice : ∀ i < X.length,
        ((X ++ Y₁).drop i).take v.length = ((X ++ Y₂).drop i).take v.length := fun i hi ↦ by
      rw [List.drop_append_of_le_length hi.le, List.drop_append_of_le_length hi.le,
        List.take_append, List.take_append, List.length_drop]
      congr 1
      have hk := Nat.sub_le v.length (X.length - i)
      calc Y₁.take (v.length - (X.length - i))
          = (Y₁.take v.length).take (v.length - (X.length - i)) := by
            rw [List.take_take, Nat.min_eq_left hk]
        _ = (Y₂.take v.length).take (v.length - (X.length - i)) := by rw [htake]
        _ = Y₂.take (v.length - (X.length - i)) := by rw [List.take_take, Nat.min_eq_left hk]
    exact ⟨fun ⟨_, _, h3, h4⟩ ↦ ⟨by omega, by omega, (hslice i h4).symm.trans h3, h4⟩,
      fun ⟨_, _, h3, h4⟩ ↦ ⟨by omega, by omega, (hslice i h4).trans h3, h4⟩⟩
  rw [wordOccurrenceCount_append_split v X Y₁, wordOccurrenceCount_append_split v X Y₂, hlt_eq]
  ring

private lemma wordOccurrenceCount_append_eq_of_le_right {A : Type*} [DecidableEq A]
    (v X Y : List A) (hY : v.length ≤ Y.length) :
    wordOccurrenceCount v (X ++ Y) + wordOccurrenceCount v (Y.take v.length) =
      wordOccurrenceCount v (X ++ Y.take v.length) + wordOccurrenceCount v Y :=
  wordOccurrenceCount_append_eq_of_take_eq v X Y (Y.take v.length) hY
    (by simp [Nat.min_eq_left hY]) (by simp [Nat.min_eq_left hY])

private lemma wordOccurrenceCount_append_eq_of_le_left {A : Type*} [DecidableEq A]
    (v X Y : List A) (hX : v.length ≤ X.length) :
    wordOccurrenceCount v (X ++ Y) + wordOccurrenceCount v (X.drop (X.length - v.length)) =
      wordOccurrenceCount v X + wordOccurrenceCount v (X.drop (X.length - v.length) ++ Y) := by
  let S := X.drop (X.length - v.length)
  have hS_len : S.length = v.length := by dsimp only [S]; rw [List.length_drop]; omega
  have h := wordOccurrenceCount_append_eq_of_take_eq v
    (X.take (X.length - v.length)) (S ++ Y) S (by simp [hS_len]) hS_len.ge
    (by rw [List.take_append_of_le_length (by rw [hS_len]),
      List.take_of_length_le (by rw [hS_len])])
  rwa [← List.append_assoc, List.take_append_drop] at h

private lemma occ_sub_of_prepend_const {A : Type*} [DecidableEq A] {v X₀ p : List A}
    {Z : ℕ → List A} (hZ : ∀ᶠ k in atTop, v.length ≤ (Z k).length ∧ (Z k).take v.length = p) :
    ∀ᶠ k in atTop, (wordOccurrenceCount v (X₀ ++ Z k) : ℤ) - (wordOccurrenceCount v (Z k) : ℤ) =
      (wordOccurrenceCount v (X₀ ++ p) : ℤ) - (wordOccurrenceCount v p : ℤ) := by
  filter_upwards [hZ] with k ⟨hlen, hp⟩
  have h := wordOccurrenceCount_append_eq_of_le_right v X₀ (Z k) hlen; rw [hp] at h
  have hz : (wordOccurrenceCount v (X₀ ++ Z k) : ℤ) + (wordOccurrenceCount v p : ℤ) =
      (wordOccurrenceCount v (X₀ ++ p) : ℤ) + (wordOccurrenceCount v (Z k) : ℤ) := by
    exact_mod_cast h
  linarith

private lemma occ_sub_of_append_const {A : Type*} [DecidableEq A] {v s Y₀ : List A}
    {Z : ℕ → List A}
    (hZ : ∀ᶠ k in atTop, v.length ≤ (Z k).length ∧
      (Z k).drop ((Z k).length - v.length) = s) :
    ∀ᶠ k in atTop, (wordOccurrenceCount v (Z k ++ Y₀) : ℤ) - (wordOccurrenceCount v (Z k) : ℤ) =
      (wordOccurrenceCount v (s ++ Y₀) : ℤ) - (wordOccurrenceCount v s : ℤ) := by
  filter_upwards [hZ] with k ⟨hlen, hs⟩
  have h := wordOccurrenceCount_append_eq_of_le_left v (Z k) Y₀ hlen; rw [hs] at h
  have hz : (wordOccurrenceCount v (Z k ++ Y₀) : ℤ) + (wordOccurrenceCount v s : ℤ) =
      (wordOccurrenceCount v (Z k) : ℤ) + (wordOccurrenceCount v (s ++ Y₀) : ℤ) := by
    exact_mod_cast h
  linarith

private lemma occ_eq_add_of_both {A : Type*} [DecidableEq A] {v s₁ p₂ : List A}
    {Z₁ Z₂ : ℕ → List A}
    (h₁ : ∀ᶠ k in atTop, v.length ≤ (Z₁ k).length ∧
      (Z₁ k).drop ((Z₁ k).length - v.length) = s₁)
    (h₂ : ∀ᶠ k in atTop, v.length ≤ (Z₂ k).length ∧ (Z₂ k).take v.length = p₂) :
    ∀ᶠ k in atTop, (wordOccurrenceCount v (Z₁ k ++ Z₂ k) : ℤ) =
      (wordOccurrenceCount v (Z₁ k) : ℤ) + (wordOccurrenceCount v (Z₂ k) : ℤ) +
        ((wordOccurrenceCount v (s₁ ++ p₂) : ℤ) -
          (wordOccurrenceCount v s₁ : ℤ) - (wordOccurrenceCount v p₂ : ℤ)) := by
  filter_upwards [h₁, h₂] with k ⟨hlen₁, hs₁⟩ ⟨hlen₂, hp₂⟩
  have hL := wordOccurrenceCount_append_eq_of_le_left v (Z₁ k) (Z₂ k) hlen₁
  have hR := wordOccurrenceCount_append_eq_of_le_right v s₁ (Z₂ k) hlen₂
  rw [hs₁] at hL; rw [hp₂] at hR
  have hzL : (wordOccurrenceCount v (Z₁ k ++ Z₂ k) : ℤ) + (wordOccurrenceCount v s₁ : ℤ) =
      (wordOccurrenceCount v (Z₁ k) : ℤ) + (wordOccurrenceCount v (s₁ ++ Z₂ k) : ℤ) := by
    exact_mod_cast hL
  have hzR : (wordOccurrenceCount v (s₁ ++ Z₂ k) : ℤ) + (wordOccurrenceCount v p₂ : ℤ) =
      (wordOccurrenceCount v (s₁ ++ p₂) : ℤ) + (wordOccurrenceCount v (Z₂ k) : ℤ) := by
    exact_mod_cast hR
  linarith

private lemma list_take_eq_of_take_left {α : Type*} {l p : List α} {k m : ℕ} (hkm : k ≤ m)
    (h : l.take m = p) : l.take k = p.take k := by
  have h1 := congrArg (List.take k) h
  simpa [List.take_take, Nat.min_eq_left hkm] using h1

private lemma list_drop_append_left {α : Type*} {A B : List α} {k : ℕ} (hk : A.length ≤ k) :
    (A ++ B).drop k = B.drop (k - A.length) := by
  rw [List.drop_append, List.drop_eq_nil_of_le hk, List.nil_append]

private lemma eventually_of_shift_nat {P : ℕ → Prop} (h : ∀ᶠ k in atTop, P (k + 1)) :
    ∀ᶠ k in atTop, P k := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  exact eventually_atTop.mpr ⟨N + 1, fun k hk ↦ by
    rw [show k = (k - 1) + 1 by omega]; exact hN (k - 1) (by omega)⟩

end BoundaryOccurrenceHelpers

/-! ### 2. Polynomial Stability API -/

section PolyStable

/-- `IsPolyStable v Z` holds when a word sequence `Z : ℕ → List A` is either eventually constant,
or has lengths tending to `+∞`, eventually constant prefix and suffix of length `v.length`, and
eventually polynomial lengths and occurrence counts of `v` of a common degree `d`. -/
def IsPolyStable {A : Type*} [DecidableEq A] (v : List A) (Z : ℕ → List A) : Prop :=
  (∃ Z₀ : List A, ∀ᶠ k in atTop, Z k = Z₀) ∨
    (Tendsto (fun k : ℕ ↦ (Z k).length) atTop atTop ∧
      (∃ p₀ s₀ : List A, ∀ᶠ k in atTop,
        (Z k).take v.length = p₀ ∧ (Z k).drop ((Z k).length - v.length) = s₀) ∧
      ∃ d : ℕ, IsEventuallyPoly d (fun k ↦ ((Z k).length : ℤ)) ∧
        IsEventuallyPoly d (fun k ↦ (wordOccurrenceCount v (Z k) : ℤ)))

/-- Definitional expansion of `IsPolyStable`. -/
theorem isPolyStable_def {A : Type*} [DecidableEq A] (v : List A) (Z : ℕ → List A) :
    IsPolyStable v Z =
      ((∃ Z₀ : List A, ∀ᶠ k in atTop, Z k = Z₀) ∨
        (Tendsto (fun k : ℕ ↦ (Z k).length) atTop atTop ∧
          (∃ p₀ s₀ : List A, ∀ᶠ k in atTop,
            (Z k).take v.length = p₀ ∧ (Z k).drop ((Z k).length - v.length) = s₀) ∧
          ∃ d : ℕ, IsEventuallyPoly d (fun k ↦ ((Z k).length : ℤ)) ∧
            IsEventuallyPoly d (fun k ↦ (wordOccurrenceCount v (Z k) : ℤ)))) := (rfl)

/-- Characterization of `IsPolyStable`. -/
@[simp, grind =]
theorem isPolyStable_iff {A : Type*} [DecidableEq A] {v : List A} {Z : ℕ → List A} :
    IsPolyStable v Z ↔
      (∃ Z₀ : List A, ∀ᶠ k in atTop, Z k = Z₀) ∨
        (Tendsto (fun k : ℕ ↦ (Z k).length) atTop atTop ∧
          (∃ p₀ s₀ : List A, ∀ᶠ k in atTop,
            (Z k).take v.length = p₀ ∧ (Z k).drop ((Z k).length - v.length) = s₀) ∧
          ∃ d : ℕ, IsEventuallyPoly d (fun k ↦ ((Z k).length : ℤ)) ∧
            IsEventuallyPoly d (fun k ↦ (wordOccurrenceCount v (Z k) : ℤ))) := Iff.rfl

/-- Constant word sequences are polynomially stable. -/
theorem isPolyStable_const {A : Type*} [DecidableEq A] (v Z₀ : List A) :
    IsPolyStable v (fun _ ↦ Z₀) := Or.inl ⟨Z₀, Eventually.of_forall fun _ ↦ rfl⟩

/-- If the forward shift `k ↦ Z (k + 1)` is polynomially stable, then so is `Z`. -/
theorem isPolyStable_of_shift {A : Type*} [DecidableEq A] {v : List A} {Z : ℕ → List A}
    (hZ : IsPolyStable v (fun k ↦ Z (k + 1))) : IsPolyStable v Z := by
  rcases hZ with ⟨Z₀, hZ₀⟩ | ⟨hlen, ⟨p₀, s₀, hps⟩, ⟨d, hdl, hdo⟩⟩
  · exact Or.inl ⟨Z₀, eventually_of_shift_nat hZ₀⟩
  · refine Or.inr ⟨?_, ⟨p₀, s₀, eventually_of_shift_nat hps⟩,
      ⟨d, isEventuallyPoly_of_shift hdl, isEventuallyPoly_of_shift hdo⟩⟩
    exact tendsto_atTop_atTop.mpr fun B ↦
      eventually_atTop.mp (eventually_of_shift_nat (hlen.eventually (eventually_ge_atTop B)))

/-- Any polynomially stable word sequence has eventually polynomial lengths and factor occurrence
counts of a common degree `d`. -/
theorem isPolyStable_poly {A : Type*} [DecidableEq A] {v : List A} {Z : ℕ → List A}
    (hZ : IsPolyStable v Z) :
    ∃ d : ℕ, IsEventuallyPoly d (fun k ↦ ((Z k).length : ℤ)) ∧
      IsEventuallyPoly d (fun k ↦ (wordOccurrenceCount v (Z k) : ℤ)) := by
  rcases hZ with ⟨Z₀, hZ₀⟩ | ⟨_, _, ⟨d, hdl, hdo⟩⟩
  · refine ⟨0, isEventuallyPoly_zero.mpr ⟨(Z₀.length : ℤ), hZ₀.mono fun k hk ↦ by simp [hk]⟩,
      isEventuallyPoly_zero.mpr
        ⟨(wordOccurrenceCount v Z₀ : ℤ), hZ₀.mono fun k hk ↦ by simp [hk]⟩⟩
  · exact ⟨d, hdl, hdo⟩

/-- Pointwise concatenation preserves `IsPolyStable`. -/
theorem isPolyStable_append {A : Type*} [DecidableEq A] {v : List A} {Z₁ Z₂ : ℕ → List A}
    (h₁ : IsPolyStable v Z₁) (h₂ : IsPolyStable v Z₂) :
    IsPolyStable v (fun k ↦ Z₁ k ++ Z₂ k) := by
  obtain ⟨d₁, hdl₁, hdo₁⟩ := isPolyStable_poly h₁; obtain ⟨d₂, hdl₂, hdo₂⟩ := isPolyStable_poly h₂
  have hlen_poly : IsEventuallyPoly (max d₁ d₂) (fun k ↦ ((Z₁ k ++ Z₂ k).length : ℤ)) :=
    isEventuallyPoly_congr (f := fun k ↦ ((Z₁ k).length : ℤ) + ((Z₂ k).length : ℤ))
      (g := fun k ↦ ((Z₁ k ++ Z₂ k).length : ℤ)) (Eventually.of_forall fun k ↦ by simp)
      (isEventuallyPoly_add (isEventuallyPoly_mono (le_max_left d₁ d₂) hdl₁)
        (isEventuallyPoly_mono (le_max_right d₁ d₂) hdl₂))
  rcases h₁ with ⟨Z₁₀, hZ₁₀⟩ | ⟨hlen₁, ⟨p₁, s₁, hps₁⟩, _⟩
  · rcases h₂ with ⟨Z₂₀, hZ₂₀⟩ | ⟨hlen₂, ⟨p₂, s₂, hps₂⟩, _⟩
    · exact Or.inl ⟨Z₁₀ ++ Z₂₀, (hZ₁₀.and hZ₂₀).mono fun k ⟨hk1, hk2⟩ ↦ by
        dsimp only; rw [hk1, hk2]⟩
    · have hZ₂_ev :=
        (hlen₂.eventually (eventually_ge_atTop v.length)).and (hps₂.mono fun _ h ↦ h.1)
      have hocc := isEventuallyPoly_congr (f := fun k ↦ (wordOccurrenceCount v (Z₂ k) : ℤ) +
          ((wordOccurrenceCount v (Z₁₀ ++ p₂) : ℤ) - (wordOccurrenceCount v p₂ : ℤ)))
        (g := fun k ↦ (wordOccurrenceCount v (Z₁ k ++ Z₂ k) : ℤ))
        ((hZ₁₀.and (occ_sub_of_prepend_const (X₀ := Z₁₀) hZ₂_ev)).mono fun k ⟨hk1, heq⟩ ↦ by
          rw [hk1]; linarith)
        (isEventuallyPoly_add (isEventuallyPoly_mono (le_max_right d₁ d₂) hdo₂)
          (isEventuallyPoly_const (max d₁ d₂) _))
      refine Or.inr ⟨tendsto_atTop_mono (fun k ↦ by simp) hlen₂,
        ⟨(Z₁₀ ++ p₂).take v.length, s₂, ?_⟩, ⟨max d₁ d₂, hlen_poly, hocc⟩⟩
      filter_upwards [hZ₁₀, hps₂, hlen₂.eventually (eventually_ge_atTop v.length)] with
        k hk1 ⟨hk2p, hk2s⟩ _
      rw [hk1, List.take_append, List.take_append,
        list_take_eq_of_take_left (Nat.sub_le v.length Z₁₀.length) hk2p]
      refine ⟨rfl, ?_⟩
      rw [List.length_append, show Z₁₀.length + (Z₂ k).length - v.length =
          Z₁₀.length + ((Z₂ k).length - v.length) by omega,
        list_drop_append_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact hk2s
  · rcases h₂ with ⟨Z₂₀, hZ₂₀⟩ | ⟨hlen₂, ⟨p₂, s₂, hps₂⟩, _⟩
    · have hZ₁_ev :=
        (hlen₁.eventually (eventually_ge_atTop v.length)).and (hps₁.mono fun _ h ↦ h.2)
      have hocc := isEventuallyPoly_congr (f := fun k ↦ (wordOccurrenceCount v (Z₁ k) : ℤ) +
          ((wordOccurrenceCount v (s₁ ++ Z₂₀) : ℤ) - (wordOccurrenceCount v s₁ : ℤ)))
        (g := fun k ↦ (wordOccurrenceCount v (Z₁ k ++ Z₂ k) : ℤ))
        ((hZ₂₀.and (occ_sub_of_append_const (Y₀ := Z₂₀) hZ₁_ev)).mono fun k ⟨hk2, heq⟩ ↦ by
          rw [hk2]; linarith)
        (isEventuallyPoly_add (isEventuallyPoly_mono (le_max_left d₁ d₂) hdo₁)
          (isEventuallyPoly_const (max d₁ d₂) _))
      refine Or.inr ⟨tendsto_atTop_mono (fun k ↦ by simp) hlen₁,
        ⟨p₁, (s₁ ++ Z₂₀).drop ((s₁ ++ Z₂₀).length - v.length), ?_⟩,
        ⟨max d₁ d₂, hlen_poly, hocc⟩⟩
      filter_upwards [hZ₂₀, hps₁, hlen₁.eventually (eventually_ge_atTop v.length)] with
        k hk2 ⟨hk1p, hk1s⟩ hlen1
      rw [hk2]; refine ⟨(List.take_append_of_le_length hlen1).trans hk1p, ?_⟩
      have hs_len : s₁.length = v.length := by rw [← hk1s, List.length_drop]; omega
      have hsplit : Z₁ k = (Z₁ k).take ((Z₁ k).length - v.length) ++ s₁ := by
        rw [← hk1s, List.take_append_drop]
      have hpref_len : ((Z₁ k).take ((Z₁ k).length - v.length)).length =
          (Z₁ k).length - v.length := by simp
      conv_lhs => rw [hsplit, List.append_assoc, List.length_append, hpref_len]
      rw [show (Z₁ k).length - v.length + (s₁ ++ Z₂₀).length - v.length =
          ((Z₁ k).length - v.length) + ((s₁ ++ Z₂₀).length - v.length) by
          rw [List.length_append, hs_len]; omega,
        list_drop_append_left (by rw [hpref_len]; exact Nat.le_add_right _ _), hpref_len,
        Nat.add_sub_cancel_left]
    · have hZ₁_ev :=
        (hlen₁.eventually (eventually_ge_atTop v.length)).and (hps₁.mono fun _ h ↦ h.2)
      have hZ₂_ev :=
        (hlen₂.eventually (eventually_ge_atTop v.length)).and (hps₂.mono fun _ h ↦ h.1)
      have hocc := isEventuallyPoly_congr
        (f := fun k ↦ (wordOccurrenceCount v (Z₁ k) : ℤ) + (wordOccurrenceCount v (Z₂ k) : ℤ) +
          ((wordOccurrenceCount v (s₁ ++ p₂) : ℤ) -
            (wordOccurrenceCount v s₁ : ℤ) - (wordOccurrenceCount v p₂ : ℤ)))
        (g := fun k ↦ (wordOccurrenceCount v (Z₁ k ++ Z₂ k) : ℤ))
        ((occ_eq_add_of_both hZ₁_ev hZ₂_ev).mono fun k hk ↦ hk.symm)
        (isEventuallyPoly_add
          (isEventuallyPoly_add (isEventuallyPoly_mono (le_max_left d₁ d₂) hdo₁)
            (isEventuallyPoly_mono (le_max_right d₁ d₂) hdo₂))
          (isEventuallyPoly_const (max d₁ d₂) _))
      refine Or.inr ⟨tendsto_atTop_mono (fun k ↦ by simp) hlen₁, ⟨p₁, s₂, ?_⟩,
        ⟨max d₁ d₂, hlen_poly, hocc⟩⟩
      filter_upwards [hps₁, hps₂, hlen₁.eventually (eventually_ge_atTop v.length),
        hlen₂.eventually (eventually_ge_atTop v.length)] with k ⟨hk1p, _⟩ ⟨_, hk2s⟩ h1 _
      refine ⟨(List.take_append_of_le_length h1).trans hk1p, ?_⟩
      rw [List.length_append, show (Z₁ k).length + (Z₂ k).length - v.length =
          (Z₁ k).length + ((Z₂ k).length - v.length) by omega,
        list_drop_append_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact hk2s

/-- Finite list `flatMap` preserves `IsPolyStable`. -/
theorem isPolyStable_list_flatMap {A ι : Type*} [DecidableEq A] {v : List A}
    (l : List ι) (F : ℕ → ι → List A) (hF : ∀ x ∈ l, IsPolyStable v (fun k ↦ F k x)) :
    IsPolyStable v (fun k ↦ l.flatMap (F k)) := by
  induction l with
  | nil => simpa using isPolyStable_const v ([] : List A)
  | cons a l ih =>
    simpa only [List.flatMap_cons] using
      isPolyStable_append (hF a List.mem_cons_self)
        (ih fun x hx ↦ hF x (List.mem_cons_of_mem _ hx))

end PolyStable

/-! ### 3. SCC Recurrence and Rank Induction -/

section RankInduction

private lemma prefix_stabilizes_of_recurrence {A : Type*} (m : ℕ) {W X Y : ℕ → List A}
    (hrec : ∀ k : ℕ, W (k + 1) = X k ++ W k ++ Y k)
    (hlen : Tendsto (fun k : ℕ ↦ (W k).length) atTop atTop)
    (hX : (∃ X₀ : List A, ∀ᶠ k in atTop, X k = X₀) ∨
      (Tendsto (fun k : ℕ ↦ (X k).length) atTop atTop ∧
        ∃ pX : List A, ∀ᶠ k in atTop, (X k).take m = pX)) :
    ∃ pW : List A, ∀ᶠ k in atTop, (W k).take m = pW := by
  rcases hX with ⟨X₀, hX₀⟩ | ⟨hlenX, ⟨pX, hpsX⟩⟩
  · obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hX₀
    by_cases hXnil : X₀ = []
    · obtain ⟨K₂, _, hK₂_len⟩ :=
        ((eventually_ge_atTop K₀).and (hlen.eventually (eventually_ge_atTop m))).exists
      have hpref : ∀ t : ℕ, W K₂ <+: W (K₂ + t) := fun t ↦ by
        induction t with
        | zero => exact List.prefix_refl _
        | succ t ih =>
          obtain ⟨tail, ht⟩ := ih
          have hstep : W (K₂ + t + 1) = W (K₂ + t) ++ Y (K₂ + t) := by
            rw [hrec, hK₀ (K₂ + t) (by omega), hXnil, List.nil_append]
          rw [← Nat.add_assoc, hstep, ← ht, List.append_assoc]; exact ⟨tail ++ Y (K₂ + t), rfl⟩
      refine ⟨(W K₂).take m, eventually_atTop.mpr ⟨K₂, fun k hk ↦ ?_⟩⟩
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk; obtain ⟨tail, ht⟩ := hpref t
      rw [← ht, List.take_append_of_le_length hK₂_len]
    · have hXpos : 1 ≤ X₀.length := List.length_pos_iff.mpr hXnil
      let rep : ℕ → List A := fun j ↦ (List.replicate j X₀).flatten
      have hrep_len : ∀ j : ℕ, (rep j).length = j * X₀.length := fun j ↦ by
        dsimp only [rep]
        rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
      have hrep_pref : ∀ j : ℕ, ∃ tail : List A, W (K₀ + j) = rep j ++ tail := fun j ↦ by
        induction j with
        | zero => exact ⟨W K₀, by simp [rep]⟩
        | succ j ih =>
          obtain ⟨tail, htail⟩ := ih; refine ⟨tail ++ Y (K₀ + j), ?_⟩
          rw [← Nat.add_assoc, hrec, hK₀ (K₀ + j) (by omega), htail]
          simp [rep, List.replicate_succ]
      refine ⟨(rep m).take m, eventually_atTop.mpr ⟨K₀ + m, fun k hk ↦ ?_⟩⟩
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk; obtain ⟨tail, htail⟩ := hrep_pref (m + t)
      have hrep_split : rep (m + t) = rep m ++ rep t := by
        dsimp only [rep]; rw [List.replicate_add, List.flatten_append]
      rw [show K₀ + m + t = K₀ + (m + t) by omega, htail, hrep_split, List.append_assoc,
        List.take_append_of_le_length (by rw [hrep_len]; exact Nat.le_mul_of_pos_right _ hXpos)]
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (hpsX.and (hlenX.eventually (eventually_ge_atTop m)))
    refine ⟨pX, eventually_atTop.mpr ⟨N + 1, fun k hk ↦ ?_⟩⟩
    have hprev := hN (k - 1) (by omega)
    rw [show k = (k - 1) + 1 by omega, hrec, List.append_assoc,
      List.take_append_of_le_length hprev.2, hprev.1]

private lemma isPolyStable_scc_recurrence {A : Type*} [DecidableEq A] {v : List A}
    {W X Y : ℕ → List A} (hrec : ∀ k : ℕ, W (k + 1) = X k ++ W k ++ Y k)
    (hlen : Tendsto (fun k : ℕ ↦ (W k).length) atTop atTop)
    (hX : IsPolyStable v X) (hY : IsPolyStable v Y) : IsPolyStable v W := by
  have hpW := prefix_stabilizes_of_recurrence v.length hrec hlen
    (hX.imp (fun h ↦ h) fun h ↦ ⟨h.1, let ⟨pX, _, hps⟩ := h.2.1; ⟨pX, hps.mono fun _ h ↦ h.1⟩⟩)
  have hsW : ∃ sW : List A, ∀ᶠ k in atTop, (W k).drop ((W k).length - v.length) = sW := by
    have hrec_rev : ∀ k : ℕ,
        (W (k + 1)).reverse = (Y k).reverse ++ (W k).reverse ++ (X k).reverse := fun k ↦ by
      rw [hrec, List.reverse_append, List.reverse_append, List.append_assoc]
    have hlen_rev : Tendsto (fun k : ℕ ↦ (W k).reverse.length) atTop atTop := by
      simpa only [List.length_reverse] using hlen
    have hY_rev : (∃ Y₀ : List A, ∀ᶠ k in atTop, (Y k).reverse = Y₀) ∨
        (Tendsto (fun k : ℕ ↦ (Y k).reverse.length) atTop atTop ∧
          ∃ pY : List A, ∀ᶠ k in atTop, (Y k).reverse.take v.length = pY) := by
      rcases hY with ⟨Y₀, hY₀⟩ | ⟨hlenY, ⟨_, sY, hpsY⟩, _⟩
      · exact Or.inl ⟨Y₀.reverse, hY₀.mono fun k hk ↦ by rw [hk]⟩
      · refine Or.inr ⟨by simpa only [List.length_reverse] using hlenY, sY.reverse,
          hpsY.mono fun k hk ↦ by rw [List.take_reverse, hk.2]⟩
    obtain ⟨pR, hpR⟩ := prefix_stabilizes_of_recurrence v.length hrec_rev hlen_rev hY_rev
    refine ⟨pR.reverse, hpR.mono fun k hk ↦ ?_⟩
    rw [List.take_reverse] at hk; rw [← hk, List.reverse_reverse]
  obtain ⟨pW, hpW_ev⟩ := hpW; obtain ⟨sW, hsW_ev⟩ := hsW
  obtain ⟨dX, hdXl, hdXo⟩ := isPolyStable_poly hX; obtain ⟨dY, hdYl, hdYo⟩ := isPolyStable_poly hY
  let d := max dX dY
  have hlen_poly : IsEventuallyPoly (d + 1) (fun k ↦ ((W k).length : ℤ)) :=
    isEventuallyPoly_succ.mpr <|
      isEventuallyPoly_congr (f := fun k ↦ ((X k).length : ℤ) + ((Y k).length : ℤ))
        (g := fun k ↦ ((W (k + 1)).length : ℤ) - ((W k).length : ℤ))
        (Eventually.of_forall fun k ↦ by rw [hrec]; simp; ring)
        (isEventuallyPoly_add (isEventuallyPoly_mono (le_max_left dX dY) hdXl)
          (isEventuallyPoly_mono (le_max_right dX dY) hdYl))
  have hW_ev := (hlen.eventually (eventually_ge_atTop v.length)).and hpW_ev
  have hdiff_left : IsEventuallyPoly dX
      (fun k ↦ (wordOccurrenceCount v (X k ++ W k) : ℤ) - (wordOccurrenceCount v (W k) : ℤ)) := by
    rcases hX with ⟨X₀, hX₀⟩ | ⟨hlenX, ⟨_, sX, hpsX⟩, _⟩
    · exact isEventuallyPoly_mono (Nat.zero_le dX) <| isEventuallyPoly_zero.mpr
        ⟨(wordOccurrenceCount v (X₀ ++ pW) : ℤ) - (wordOccurrenceCount v pW : ℤ),
          (hX₀.and (occ_sub_of_prepend_const (X₀ := X₀) hW_ev)).mono fun k ⟨hkX, heq⟩ ↦ by
            rw [hkX]; exact heq⟩
    · have hX_ev :=
        (hlenX.eventually (eventually_ge_atTop v.length)).and (hpsX.mono fun _ h ↦ h.2)
      exact isEventuallyPoly_congr (f := fun k ↦ (wordOccurrenceCount v (X k) : ℤ) +
          ((wordOccurrenceCount v (sX ++ pW) : ℤ) -
            (wordOccurrenceCount v sX : ℤ) - (wordOccurrenceCount v pW : ℤ)))
        (g := fun k ↦ (wordOccurrenceCount v (X k ++ W k) : ℤ) - (wordOccurrenceCount v (W k) : ℤ))
        ((occ_eq_add_of_both hX_ev hW_ev).mono fun k hk ↦ by linarith)
        (isEventuallyPoly_add hdXo (isEventuallyPoly_const dX _))
  have hs_XW : ∀ᶠ k in atTop, v.length ≤ (X k ++ W k).length ∧
      (X k ++ W k).drop ((X k ++ W k).length - v.length) = sW := by
    filter_upwards [hsW_ev, hlen.eventually (eventually_ge_atTop v.length)] with k hks hkw
    refine ⟨by simp; omega, ?_⟩
    rw [List.length_append, show (X k).length + (W k).length - v.length =
        (X k).length + ((W k).length - v.length) by omega,
      list_drop_append_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact hks
  have hdiff_right : IsEventuallyPoly dY
      (fun k ↦ (wordOccurrenceCount v (W (k + 1)) : ℤ) -
        (wordOccurrenceCount v (X k ++ W k) : ℤ)) := by
    rcases hY with ⟨Y₀, hY₀⟩ | ⟨hlenY, ⟨pY, _, hpsY⟩, _⟩
    · exact isEventuallyPoly_mono (Nat.zero_le dY) <| isEventuallyPoly_zero.mpr
        ⟨(wordOccurrenceCount v (sW ++ Y₀) : ℤ) - (wordOccurrenceCount v sW : ℤ),
          (hY₀.and (occ_sub_of_append_const (Y₀ := Y₀) hs_XW)).mono fun k ⟨hkY, heq⟩ ↦ by
            rw [hrec, hkY]; exact heq⟩
    · have hY_ev :=
        (hlenY.eventually (eventually_ge_atTop v.length)).and (hpsY.mono fun _ h ↦ h.1)
      exact isEventuallyPoly_congr (f := fun k ↦ (wordOccurrenceCount v (Y k) : ℤ) +
          ((wordOccurrenceCount v (sW ++ pY) : ℤ) -
            (wordOccurrenceCount v sW : ℤ) - (wordOccurrenceCount v pY : ℤ)))
        (g := fun k ↦ (wordOccurrenceCount v (W (k + 1)) : ℤ) -
          (wordOccurrenceCount v (X k ++ W k) : ℤ))
        ((occ_eq_add_of_both hs_XW hY_ev).mono fun k hk ↦ by rw [hrec]; linarith)
        (isEventuallyPoly_add hdYo (isEventuallyPoly_const dY _))
  have hocc_poly : IsEventuallyPoly (d + 1) (fun k ↦ (wordOccurrenceCount v (W k) : ℤ)) :=
    isEventuallyPoly_succ.mpr <|
      isEventuallyPoly_congr
        (f := fun k ↦ ((wordOccurrenceCount v (X k ++ W k) : ℤ) -
          (wordOccurrenceCount v (W k) : ℤ)) +
          ((wordOccurrenceCount v (W (k + 1)) : ℤ) -
            (wordOccurrenceCount v (X k ++ W k) : ℤ)))
        (g := fun k ↦ (wordOccurrenceCount v (W (k + 1)) : ℤ) -
          (wordOccurrenceCount v (W k) : ℤ))
        (Eventually.of_forall fun k ↦ by ring)
        (isEventuallyPoly_add (isEventuallyPoly_mono (le_max_left dX dY) hdiff_left)
          (isEventuallyPoly_mono (le_max_right dX dY) hdiff_right))
  exact Or.inr ⟨hlen, ⟨pW, sW, hpW_ev.and hsW_ev⟩, ⟨d + 1, hlen_poly, hocc_poly⟩⟩

/-- When every unbounded letter of a pure morphic word `w` generated by `φ` has factor frequency
`0`, every iterate sequence `k ↦ (φ^[k * P + r] (FreeMonoid.of a)).toList` for a reachable letter
`a` is polynomially stable, proved by induction on `letterRank φ a`. -/
theorem isPolyStable_iterate_of_reach {A : Type*} [Fintype A] [DecidableEq A] {w : ℕ → A}
    {φ : FreeMonoid A →* FreeMonoid A} (hw : IsPureMorphicWith w φ)
    (hunb : ∀ a : A, FreeMonoid.IsUnboundedLetter φ a → HasFactorFrequency w [a] 0)
    (v : List A) {P N_B : ℕ} (hP : 0 < P)
    (hPB : ∀ a : A, FreeMonoid.IsBoundedLetter φ a →
      ∀ n : ℕ, N_B ≤ n → φ^[n + P] (FreeMonoid.of a) = φ^[n] (FreeMonoid.of a))
    (hQ_dvd : (Fintype.card A).factorial ∣ P) :
    ∀ R : ℕ, ∀ a : A, letterRank φ a ≤ R →
      Reach φ (isPureMorphicWith_iff.mp hw).2.choose a →
      ∀ r : ℕ, IsPolyStable v (fun k ↦ (φ^[k * P + r] (FreeMonoid.of a)).toList) := by
  have hφ := (isPureMorphicWith_iff.mp hw).1
  let b := (isPureMorphicWith_iff.mp hw).2.choose
  intro R
  induction R with
  | zero => intro a ha _ _; exfalso; have hpos := letterRank_pos φ a; omega
  | succ R ih =>
    intro a ha_rank hba
    by_cases ha_bd : FreeMonoid.IsBoundedLetter φ a
    · intro r
      refine Or.inl ⟨(φ^[N_B * P + r] (FreeMonoid.of a)).toList,
        eventually_atTop.mpr ⟨N_B, fun k hk ↦ ?_⟩⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      have hstep : ∀ t : ℕ, φ^[(N_B + t) * P + r] (FreeMonoid.of a) =
          φ^[N_B * P + r] (FreeMonoid.of a) := fun t ↦ by
        induction t with
        | zero => simp
        | succ t iht =>
          have h2 : N_B ≤ (N_B + t) * P + r :=
            Nat.le_trans (Nat.le_mul_of_pos_right N_B hP)
              (Nat.le_trans (Nat.mul_le_mul_right P (Nat.le_add_right N_B t))
                (Nat.le_add_right _ _))
          rw [show (N_B + (t + 1)) * P + r = ((N_B + t) * P + r) + P by ring,
            hPB a ha_bd _ h2, iht]
      dsimp only; rw [hstep m]
    · have ha_unb : FreeMonoid.IsUnboundedLetter φ a := by
        rw [FreeMonoid.isUnboundedLetter_def]; exact ha_bd
      by_cases hpos_a : ReachPos φ a a
      · have hC_stable : ∀ c ∈ sccFinset φ a,
            IsPolyStable v (fun k ↦ (φ^[k * P] (FreeMonoid.of c)).toList) := fun c hc ↦ by
          have hc_mem : Reach φ a c ∧ Reach φ c a := mem_sccFinset_iff.mp hc
          obtain ⟨L, R_list, hLR, hL_out, hR_out⟩ :=
            scc_iterate_decomposition hw hunb hba ha_unb hpos_a hQ_dvd c hc
          have hsub_stable : ∀ l : List A, (∀ x ∈ l, x ∉ sccFinset φ a) →
              (∀ x ∈ l, Reach φ c x) →
              IsPolyStable v (fun k ↦ (φ^[k * P] (FreeMonoid.ofList l)).toList) :=
            fun l hl_out hl_reach ↦ by
              have hflat : (fun k : ℕ ↦ (φ^[k * P] (FreeMonoid.ofList l)).toList) =
                  (fun k : ℕ ↦ l.flatMap fun x ↦ (φ^[k * P] (FreeMonoid.of x)).toList) := by
                ext k; rw [← FreeMonoid.iterHom_apply, FreeMonoid.toList_map_ofList]
                simp only [FreeMonoid.iterHom_apply]
              rw [hflat]
              refine isPolyStable_list_flatMap l _ fun x hx ↦ ?_
              have hax := reach_trans hc_mem.1 (hl_reach x hx)
              have hnot : ¬ Reach φ x a := fun hxa ↦
                hl_out x hx (mem_sccFinset_iff.mpr ⟨hax, hxa⟩)
              have hlt := letterRank_lt_of_reach_not_reach hax hnot
              simpa using ih x (by omega) (reach_trans hba hax) 0
          have hX := hsub_stable L hL_out fun x hx ↦
            reach_iff.mpr ⟨P, by rw [hLR]; simp [hx]⟩
          have hY := hsub_stable R_list hR_out fun x hx ↦
            reach_iff.mpr ⟨P, by rw [hLR]; simp [hx]⟩
          have hrec : ∀ k : ℕ,
              (φ^[(k + 1) * P] (FreeMonoid.of c)).toList =
                (φ^[k * P] (FreeMonoid.ofList L)).toList ++
                  (φ^[k * P] (FreeMonoid.of c)).toList ++
                  (φ^[k * P] (FreeMonoid.ofList R_list)).toList := fun k ↦ by
            rw [Nat.add_one_mul, Function.iterate_add_apply,
              ← FreeMonoid.ofList_toList (φ^[P] (FreeMonoid.of c)), hLR,
              FreeMonoid.ofList_append, FreeMonoid.ofList_cons, iterate_map_mul,
              iterate_map_mul, FreeMonoid.toList_mul, FreeMonoid.toList_mul, List.append_assoc]
          have hc_unb : FreeMonoid.IsUnboundedLetter φ c := by
            obtain ⟨m, hm⟩ := reach_iff.mp hc_mem.2
            exact FreeMonoid.isUnboundedLetter_of_mem_iterate ha_unb hm
          have hW_len : Tendsto (fun k : ℕ ↦ (φ^[k * P] (FreeMonoid.of c)).toList.length)
              atTop atTop :=
            (FreeMonoid.IsUnboundedLetter.tendsto_length hφ hc_unb).comp
              ((tendsto_id.nsmul_atTop hP).congr fun k ↦ by simp [mul_comm])
          exact isPolyStable_scc_recurrence hrec hW_len hX hY
        intro r
        have hr_eq : (fun k : ℕ ↦ (φ^[k * P + r] (FreeMonoid.of a)).toList) =
            (fun k : ℕ ↦ ((φ^[r] (FreeMonoid.of a)).toList.flatMap
              fun x ↦ (φ^[k * P] (FreeMonoid.of x)).toList)) := by
          ext k
          rw [Function.iterate_add_apply, ← FreeMonoid.ofList_toList (φ^[r] (FreeMonoid.of a)),
            ← FreeMonoid.iterHom_apply, FreeMonoid.toList_map_ofList]
          simp only [FreeMonoid.iterHom_apply]
        rw [hr_eq]
        refine isPolyStable_list_flatMap _ _ fun x hx ↦ ?_
        by_cases hxC : x ∈ sccFinset φ a
        · simpa using hC_stable x hxC
        · have hax : Reach φ a x := reach_iff.mpr ⟨r, hx⟩
          have hnot : ¬ Reach φ x a := fun hxa ↦ hxC (mem_sccFinset_iff.mpr ⟨hax, hxa⟩)
          have hlt := letterRank_lt_of_reach_not_reach hax hnot
          simpa using ih x (by omega) (reach_trans hba hax) 0
      · have hstep_lt : ∀ c ∈ (φ (FreeMonoid.of a)).toList,
            Reach φ b c ∧ letterRank φ c ≤ R := fun c hc ↦ by
          have hac : Reach φ a c := reach_iff.mpr ⟨1, by simpa using hc⟩
          have hnot : ¬ Reach φ c a := fun hca ↦
            hpos_a (reachPos_trans_reach
              (reachPos_iff.mpr ⟨1, Nat.zero_lt_one, by simpa using hc⟩) hca)
          have hlt := letterRank_lt_of_reach_not_reach hac hnot
          exact ⟨reach_trans hba hac, by omega⟩
        have hpos_r : ∀ r' : ℕ,
            IsPolyStable v (fun k ↦ (φ^[k * P + (r' + 1)] (FreeMonoid.of a)).toList) :=
          fun r' ↦ by
            have heq : (fun k : ℕ ↦ (φ^[k * P + (r' + 1)] (FreeMonoid.of a)).toList) =
                (fun k : ℕ ↦ ((φ (FreeMonoid.of a)).toList.flatMap
                  fun c ↦ (φ^[k * P + r'] (FreeMonoid.of c)).toList)) := by
              ext k; rw [← Nat.add_assoc, Function.iterate_add_apply, Function.iterate_one,
                ← FreeMonoid.ofList_toList (φ (FreeMonoid.of a)), ← FreeMonoid.iterHom_apply,
                FreeMonoid.toList_map_ofList]
              simp only [FreeMonoid.iterHom_apply]
            rw [heq]
            exact isPolyStable_list_flatMap _ _ fun c hc ↦
              ih c (hstep_lt c hc).2 (hstep_lt c hc).1 r'
        intro r
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · refine isPolyStable_of_shift ?_
          have hP1 : ∀ k : ℕ, (k + 1) * P + 0 = k * P + ((P - 1) + 1) := fun k ↦ by
            rw [Nat.add_one_mul]; omega
          simp_rw [Nat.add_zero] at hP1 ⊢; simpa only [hP1] using hpos_r (P - 1)
        · rw [show r = (r - 1) + 1 by omega]; exact hpos_r (r - 1)

end RankInduction

end Papers.arxiv_2405_18696
