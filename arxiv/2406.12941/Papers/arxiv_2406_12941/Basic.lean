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

public import Papers.arxiv_2406_12941.Defs

/-!
# Preliminary Structural Results for `t`-Metered Parking Functions

This module establishes the preliminary structural properties of `t`-metered `(m, n)`-parking
functions from Section 2 of `arXiv:2406.12941v1`, proved under standard Lean axioms: the necessary
sliding-window inequality and its insufficiency counterexample, emptiness when `n < m` and `n ≤ t`,
collapse to rectangular and classical parking functions when `m - 1 ≤ t`, the `0`-meter loading-zone
count `n ^ m`, non-invariance under car permutations and cyclic shifts, non-nesting across meters,
inclusion of classical `(m, n)`-parking functions for all meters `t`, and the meter-monotonicity
conjecture together with its unconditional boundary cases.

## Main declarations

* `metered_window_le_card_of_isMeteredParkingFunction`, `window_ineq_not_sufficient_witness`,
  `mpfCount_eq_zero_of_lt_of_le`.
* `meteredOutcome_eq_classicalOutcome_of_le`, `meteredParkingFunctions_eq_rectParkingFunctions`,
  `meteredParkingFunctions_same_of_le`, `meteredParkingFunctions_eq_of_ge`,
  `isRectParkingFunction_prefix_succ_of_isMetered`, `mpfCount_zero_right`.
* `permuteCars`, `meteredOutcome_two_2222345`, `meteredOutcome_one_2222345`,
  `mem_sdiff_meteredParkingFunctions_2222345`, `meteredOutcome_one_444`, `meteredOutcome_two_444`,
  `mem_sdiff_meteredParkingFunctions_444`, `meteredOutcome_le_classicalOutcome`,
  `isMeteredParkingFunction_of_isRectParkingFunction`,
  `rectParkingFunctions_subset_meteredParkingFunctions`.
* `MeteredParkingMonotoneConjecture`, `meteredParkingMonotoneConjecture_def`,
  `meteredParkingMonotoneConjecture_iff`, `mpfCount_le_zero_meter`, `mpfCount_eq_of_sub_one_le`,
  `mpfCount_le_of_sub_one_le`.

## Source correspondence

* `main.tex` (`arXiv:2406.12941v1`), Section 1 & Section 2: `\label{thm:characterization
  metered}`, and accompanying propositions and examples.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_12941

open Combinatorics

private lemma card_fin_filter_Ico {N : ℕ} (a : ℕ) {b : ℕ} (hb : b ≤ N) :
    (Finset.univ.filter fun k : Fin N ↦ a ≤ k.1 ∧ k.1 < b).card = b - a := by
  rw [← Nat.card_Ico a b]
  refine Finset.card_bij (fun k _ ↦ k.1)
    (fun k hk ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hk).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun r hr ↦ ⟨⟨r, lt_of_lt_of_le (Finset.mem_Ico.mp hr).2 hb⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hr⟩, rfl⟩)


/-! ### Necessary sliding-window condition, empty regime, and unmetered collapse -/

/-- **Necessary sliding-window condition for `t`-metered parking functions**: if
`α : Fin m → Fin n` is a `t`-metered `(m, n)`-parking function, then for every spot threshold
`s : Fin n` (representing `i = s.1 + 1 ∈ {1, …, n}`) and every window start `j₀ : ℕ` with
`j₀ + t < m` (representing `j = j₀ + 1 ∈ {1, …, m - t}`), at least `t + 1 - n + (s.1 + 1)` cars in
`{j₀, …, j₀ + t}` prefer a spot `≤ s`. -/
theorem metered_window_le_card_of_isMeteredParkingFunction {t m n : ℕ} {α : Fin m → Fin n}
    (hα : IsMeteredParkingFunction t α) (s : Fin n) {j₀ : ℕ} (hj : j₀ + t < m) :
    (t : ℤ) + 1 - n + (s.1 + 1) ≤
      ((Finset.univ.filter fun k : Fin m ↦ j₀ ≤ k.1 ∧ k.1 ≤ j₀ + t ∧ α k ≤ s).card : ℤ) := by
  let W := Finset.univ.filter fun k : Fin m ↦ j₀ ≤ k.1 ∧ k.1 ≤ j₀ + t
  have hWcard : W.card = t + 1 := by
    have hfilt : W = Finset.univ.filter fun k : Fin m ↦ j₀ ≤ k.1 ∧ k.1 < j₀ + t + 1 := by
      ext k; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt, card_fin_filter_Ico j₀ (Nat.succ_le_of_lt hj)]; omega
  let Lo := W.filter fun k ↦ α k ≤ s
  let Hi := W.filter fun k ↦ s < α k
  have hLo_eq : Lo = Finset.univ.filter fun k : Fin m ↦ j₀ ≤ k.1 ∧ k.1 ≤ j₀ + t ∧ α k ≤ s := by
    ext k; simp only [Lo, W, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  have hpart : Lo.card + Hi.card = t + 1 := by
    have hcompl : Hi = W.filter fun k ↦ ¬ α k ≤ s := Finset.filter_congr fun _ _ ↦ not_le.symm
    rw [hcompl, Finset.card_filter_add_card_filter_not, hWcard]
  have hHi_le : Hi.card ≤ n - (s.1 + 1) := by
    have hgt : (Finset.univ.filter fun p : Fin n ↦ s < p).card = n - (s.1 + 1) := by
      have hf : (Finset.univ.filter fun p : Fin n ↦ s < p) =
          Finset.univ.filter fun p : Fin n ↦ s.1 + 1 ≤ p.1 ∧ p.1 < n := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, p.2, and_true]
        omega
      rw [hf, card_fin_filter_Ico (s.1 + 1) le_rfl]
    rw [← hgt]
    refine Finset.card_le_card_of_injOn (meteredOutcomeSpot t α hα) (fun k hk ↦ ?_)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
    · have hsk : s < α k := (Finset.mem_filter.mp hk).2
      have hle := le_of_meteredOutcome_eq_some (meteredOutcome_eq_some_meteredOutcomeSpot t α hα k)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hsk hle⟩)
    · obtain ⟨hlo₁, hhi₁⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hk₁).1).2
      obtain ⟨hlo₂, hhi₂⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hk₂).1).2
      have ho₁ := meteredOutcome_eq_some_meteredOutcomeSpot t α hα k₁
      have ho₂ := meteredOutcome_eq_some_meteredOutcomeSpot t α hα k₂
      rw [heq] at ho₁
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exact False.elim (meteredOccupiedBefore_injective_window hlt (by omega) ho₁ ho₂)
      · rfl
      · exact False.elim (meteredOccupiedBefore_injective_window hgt (by omega) ho₂ ho₁)
  have hs_lt : s.1 < n := s.2
  rw [← hLo_eq]; omega

/-- **Insufficiency witness for the sliding-window condition**: at `t = 1, m = 3, n = 2`, the tuple
`![0, 0, 1]` satisfies the sliding-window inequality for all `s : Fin 2` and `j₀` with `j₀ + 1 < 3`,
yet is not a `1`-metered `(3, 2)`-parking function. -/
theorem window_ineq_not_sufficient_witness :
    (∀ (s : Fin 2) (j₀ : ℕ), j₀ + 1 < 3 →
      ((1 : ℤ) + 1 - 2 + (s.1 + 1)) ≤
        ((Finset.univ.filter fun k : Fin 3 ↦
          j₀ ≤ k.1 ∧ k.1 ≤ j₀ + 1 ∧ (![0, 0, 1] : Fin 3 → Fin 2) k ≤ s).card : ℤ)) ∧
      ¬ IsMeteredParkingFunction 1 (![0, 0, 1] : Fin 3 → Fin 2) := by
  refine ⟨fun s j₀ hj ↦ ?_, by decide⟩
  have hj' : j₀ = 0 ∨ j₀ = 1 := by omega
  rcases hj' with rfl | rfl <;> fin_cases s <;> decide

/-- When `n < m` and `n ≤ t`, no preference tuple `α : Fin m → Fin n` is a `t`-metered parking
function. -/
theorem not_isMeteredParkingFunction_of_lt_of_le {m n t : ℕ} (hmn : n < m) (htn : n ≤ t)
    (α : Fin m → Fin n) : ¬ IsMeteredParkingFunction t α := by
  intro hα
  let carN : Fin m := ⟨n, hmn⟩
  have hcard : (meteredOccupiedBefore t α carN).card = n := by
    rw [card_meteredOccupiedBefore_eq_min_of_isSome (fun k _ _ ↦ hα k)]
    exact Nat.min_eq_left htn
  have huniv : meteredOccupiedBefore t α carN = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hcard)
  have hnone : meteredOutcome t α carN = none := by
    rw [meteredOutcome_eq_firstAvailableSpot, huniv, firstAvailableSpot_univ]
  have his := hα carN
  rw [hnone] at his; cases his

/-- When `n < m` and `n ≤ t`, `meteredParkingFunctions m n t` is empty. -/
theorem meteredParkingFunctions_eq_empty_of_lt_of_le {m n t : ℕ} (hmn : n < m) (htn : n ≤ t) :
    meteredParkingFunctions m n t = ∅ := by
  ext α; simp [not_isMeteredParkingFunction_of_lt_of_le hmn htn α]

/-- **Empty metered regime**: if `n < m` and `n ≤ t`, then `mpfCount m n t = 0`. -/
theorem mpfCount_eq_zero_of_lt_of_le {m n t : ℕ} (hmn : n < m) (htn : n ≤ t) :
    mpfCount m n t = 0 := by
  rw [mpfCount_def, meteredParkingFunctions_eq_empty_of_lt_of_le hmn htn, Finset.card_empty]

/-- When `m - 1 ≤ t`, `meteredOccupiedBefore t α i` coincides with `classicalOccupiedBefore α i` at
every step `i : Fin m`. -/
theorem meteredOccupiedBefore_eq_classicalOccupiedBefore_of_le {m n t : ℕ} (ht : m - 1 ≤ t)
    (α : Fin m → Fin n) (i : Fin m) :
    meteredOccupiedBefore t α i = classicalOccupiedBefore α i := by
  induction hd : i.1 using Nat.strong_induction_on generalizing i with
  | _ d ih =>
    subst hd
    ext p
    simp only [mem_meteredOccupiedBefore, mem_classicalOccupiedBefore]
    refine exists_congr fun k ↦ ?_
    constructor
    · rintro ⟨hki, _, hkp⟩
      have hkeq : meteredOutcome t α k = classicalOutcome α k := by
        rw [meteredOutcome_eq_firstAvailableSpot, classicalOutcome_eq_firstAvailableSpot,
          ih k.1 hki k rfl]
      exact ⟨hki, hkeq ▸ hkp⟩
    · rintro ⟨hki, hkp⟩
      have hkeq : meteredOutcome t α k = classicalOutcome α k := by
        rw [meteredOutcome_eq_firstAvailableSpot, classicalOutcome_eq_firstAvailableSpot,
          ih k.1 hki k rfl]
      have hi_lt : i.1 < m := i.2
      exact ⟨hki, by omega, hkeq.symm ▸ hkp⟩

/-- **Unmetered outcome collapse**: when `m - 1 ≤ t`, `meteredOutcome t α = classicalOutcome α`. -/
theorem meteredOutcome_eq_classicalOutcome_of_le {m n t : ℕ} (ht : m - 1 ≤ t)
    (α : Fin m → Fin n) :
    meteredOutcome t α = classicalOutcome α := by
  funext i
  rw [meteredOutcome_eq_firstAvailableSpot, classicalOutcome_eq_firstAvailableSpot,
    meteredOccupiedBefore_eq_classicalOccupiedBefore_of_le ht]

/-- When `m - 1 ≤ t`, `IsMeteredParkingFunction t α` is equivalent to `IsRectParkingFunction α`. -/
theorem isMeteredParkingFunction_iff_isRectParkingFunction_of_le {m n t : ℕ} (ht : m - 1 ≤ t)
    (α : Fin m → Fin n) :
    IsMeteredParkingFunction t α ↔ IsRectParkingFunction α := by
  rw [isMeteredParkingFunction_iff, meteredOutcome_eq_classicalOutcome_of_le ht,
    forall_classicalOutcome_isSome_iff, isRectParkingFunction_iff]

/-- **Unmetered collapse of `MPF_{m,n}(t)`**: when `m - 1 ≤ t`, `meteredParkingFunctions m n t`
coincides with `rectParkingFunctions m n`. -/
theorem meteredParkingFunctions_eq_rectParkingFunctions {m n t : ℕ} (ht : m - 1 ≤ t) :
    meteredParkingFunctions m n t = rectParkingFunctions m n := by
  ext α; simp [isMeteredParkingFunction_iff_isRectParkingFunction_of_le ht]

/-- For `m = n` and `n - 1 ≤ t`, `meteredParkingFunctions n n t` equals `parkingFunctions n`. -/
theorem meteredParkingFunctions_same_of_le {n t : ℕ} (ht : n - 1 ≤ t) :
    meteredParkingFunctions n n t = parkingFunctions n := by
  rw [meteredParkingFunctions_eq_rectParkingFunctions ht, rectParkingFunctions_same]

/-- Stabilization above `m - 1`: for `t₁, t₂ ≥ m - 1`,
`meteredParkingFunctions m n t₁ = meteredParkingFunctions m n t₂`. -/
theorem meteredParkingFunctions_eq_of_ge {m n t₁ t₂ : ℕ} (ht₁ : m - 1 ≤ t₁) (ht₂ : m - 1 ≤ t₂) :
    meteredParkingFunctions m n t₁ = meteredParkingFunctions m n t₂ :=
  (meteredParkingFunctions_eq_rectParkingFunctions ht₁).trans
    (meteredParkingFunctions_eq_rectParkingFunctions ht₂).symm

/-- When `t + 1 ≤ m`, the first `t + 1` entries of any `t`-metered `(m, n)`-parking function form a
rectangular `(t + 1, n)`-parking function. -/
theorem isRectParkingFunction_prefix_succ_of_isMetered {t m n : ℕ} (htm : t + 1 ≤ m)
    {α : Fin m → Fin n} (hα : IsMeteredParkingFunction t α) :
    IsRectParkingFunction (α ∘ Fin.castLE htm) :=
  (isMeteredParkingFunction_iff_isRectParkingFunction_of_le (Nat.le_refl t) _).mp
    (isMeteredParkingFunction_castLE htm hα)

/-! ### Zero-meter loading zone, permutation non-invariance, and non-nesting -/

@[simp, grind =]
theorem meteredOccupiedBefore_zero_meter {m n : ℕ} (α : Fin m → Fin n) (i : Fin m) :
    meteredOccupiedBefore 0 α i = ∅ := by
  ext p
  simp only [mem_meteredOccupiedBefore, Nat.add_zero, Finset.notMem_empty, iff_false]
  rintro ⟨_, hlt, hle, _⟩
  exact lt_irrefl _ (lt_of_lt_of_le hlt hle)

@[simp, grind =]
theorem meteredOutcome_zero_meter {m n : ℕ} (α : Fin m → Fin n) (i : Fin m) :
    meteredOutcome 0 α i = some (α i) := by
  rw [meteredOutcome_eq_firstAvailableSpot, meteredOccupiedBefore_zero_meter,
    firstAvailableSpot_empty]

/-- Every preference tuple `α : Fin m → Fin n` is a `0`-metered `(m, n)`-parking function. -/
theorem isMeteredParkingFunction_zero {m n : ℕ} (α : Fin m → Fin n) :
    IsMeteredParkingFunction 0 α := fun i ↦ by
  rw [meteredOutcome_zero_meter]; rfl

@[simp, grind =]
theorem meteredParkingFunctions_zero_right (m n : ℕ) :
    meteredParkingFunctions m n 0 = Finset.univ := by
  ext α
  simp only [mem_meteredParkingFunctions, Finset.mem_univ, iff_true]
  exact isMeteredParkingFunction_zero α

/-- **Zero-meter count**: `mpf_{m,n}(0) = n ^ m` for all `m, n : ℕ`. -/
@[simp, grind =]
theorem mpfCount_zero_right (m n : ℕ) : mpfCount m n 0 = n ^ m := by
  rw [mpfCount_def, meteredParkingFunctions_zero_right, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

/-- Action of a car permutation `σ : Equiv.Perm (Fin m)` on preference tuples `α : Fin m → Fin n`,
defined by `σ(α)_i = α_{σ⁻¹(i)}`. -/
def permuteCars {m n : ℕ} (σ : Equiv.Perm (Fin m)) (α : Fin m → Fin n) : Fin m → Fin n :=
  α ∘ σ.symm

theorem permuteCars_def {m n : ℕ} (σ : Equiv.Perm (Fin m)) (α : Fin m → Fin n) :
    permuteCars σ α = α ∘ σ.symm :=
  rfl

@[simp, grind =]
theorem permuteCars_apply {m n : ℕ} (σ : Equiv.Perm (Fin m)) (α : Fin m → Fin n) (i : Fin m) :
    permuteCars σ α i = α (σ.symm i) :=
  rfl

/-- Benchmark witness (`t = 2, m = 4, n = 6`): `![5, 1, 4, 5]` (representing `(6, 2, 5, 6)`) belongs
to `meteredParkingFunctions 4 6 2`. -/
theorem mem_meteredParkingFunctions_5145 :
    (![5, 1, 4, 5] : Fin 4 → Fin 6) ∈ meteredParkingFunctions 4 6 2 := by
  rw [mem_meteredParkingFunctions]; decide

/-- Rearranging `![5, 1, 4, 5]` to `![5, 5, 4, 1]` leaves `meteredParkingFunctions 4 6 2`. -/
theorem notMem_meteredParkingFunctions_5541_and_perm :
    (∃ σ : Equiv.Perm (Fin 4),
      permuteCars σ (![5, 1, 4, 5] : Fin 4 → Fin 6) = ![5, 5, 4, 1]) ∧
      (![5, 5, 4, 1] : Fin 4 → Fin 6) ∉ meteredParkingFunctions 4 6 2 := by
  refine ⟨⟨{ toFun := ![1, 3, 2, 0], invFun := ![3, 0, 2, 1],
             left_inv := by decide, right_inv := by decide }, by decide⟩, ?_⟩
  rw [mem_meteredParkingFunctions]; decide

/-- Applying a left cyclic shift to `![5, 1, 4, 5]` yields `![1, 4, 5, 5]`, which does not belong to
`meteredParkingFunctions 4 6 2`. -/
theorem notMem_meteredParkingFunctions_1455_cyclic :
    (∃ σ : Equiv.Perm (Fin 4), (∀ i : Fin 4, σ.symm i = i + 1) ∧
      permuteCars σ (![5, 1, 4, 5] : Fin 4 → Fin 6) = ![1, 4, 5, 5]) ∧
      (![1, 4, 5, 5] : Fin 4 → Fin 6) ∉ meteredParkingFunctions 4 6 2 := by
  refine ⟨⟨{ toFun := ![3, 0, 1, 2], invFun := ![1, 2, 3, 0],
             left_inv := by decide, right_inv := by decide }, by decide, by decide⟩, ?_⟩
  rw [mem_meteredParkingFunctions]; decide

/-- Under a `2`-step meter on `6` spots, `![2, 2, 2, 2, 3, 4, 5]` (representing one-indexed
`(3, 3, 3, 3, 4, 5, 6)`) has sequential outcome `(3, 4, 5, 3, 4, 5, 6)`. -/
theorem meteredOutcome_two_2222345 :
    meteredOutcome 2 (![2, 2, 2, 2, 3, 4, 5] : Fin 7 → Fin 6) =
      ![some 2, some 3, some 4, some 2, some 3, some 4, some 5] := by
  funext i; fin_cases i <;> decide

/-- Under a `1`-step meter on `6` spots, `![2, 2, 2, 2, 3, 4, 5]` has sequential outcome
`(3, 4, 3, 4, 5, 6, X)`, where car `6` fails to park. -/
theorem meteredOutcome_one_2222345 :
    meteredOutcome 1 (![2, 2, 2, 2, 3, 4, 5] : Fin 7 → Fin 6) =
      ![some 2, some 3, some 2, some 3, some 4, some 5, none] := by
  funext i; fin_cases i <;> decide

/-- Non-nesting witness (`MPF_{7,6}(2) \ MPF_{7,6}(1)`): `![2, 2, 2, 2, 3, 4, 5]` is a `2`-metered
`(7, 6)`-parking function but not a `1`-metered `(7, 6)`-parking function. -/
theorem mem_sdiff_meteredParkingFunctions_2222345 :
    (![2, 2, 2, 2, 3, 4, 5] : Fin 7 → Fin 6) ∈
      meteredParkingFunctions 7 6 2 \ meteredParkingFunctions 7 6 1 := by
  rw [Finset.mem_sdiff, mem_meteredParkingFunctions, mem_meteredParkingFunctions]; decide

/-- Under a `1`-step meter on `6` spots, `![4, 4, 4]` (one-indexed `(5, 5, 5)`) has sequential
outcome `(5, 6, 5)`. -/
theorem meteredOutcome_one_444 :
    meteredOutcome 1 (![4, 4, 4] : Fin 3 → Fin 6) = ![some 4, some 5, some 4] := by
  funext i; fin_cases i <;> decide

/-- Under a `2`-step meter on `6` spots, `![4, 4, 4]` has sequential outcome `(5, 6, X)`, where
car `2` fails to park. -/
theorem meteredOutcome_two_444 :
    meteredOutcome 2 (![4, 4, 4] : Fin 3 → Fin 6) = ![some 4, some 5, none] := by
  funext i; fin_cases i <;> decide

/-- Reverse non-nesting witness (`MPF_{3,6}(1) \ MPF_{3,6}(2)`): `![4, 4, 4]` is a `1`-metered
`(3, 6)`-parking function but not a `2`-metered `(3, 6)`-parking function. -/
theorem mem_sdiff_meteredParkingFunctions_444 :
    (![4, 4, 4] : Fin 3 → Fin 6) ∈
      meteredParkingFunctions 3 6 1 \ meteredParkingFunctions 3 6 2 := by
  rw [Finset.mem_sdiff, mem_meteredParkingFunctions, mem_meteredParkingFunctions]; decide

/-! ### Classical parking dominance and the meter-monotonicity conjecture -/

private lemma exists_firstAvailableSpot_le_of_notMem {n : ℕ} {occ : Finset (Fin n)}
    {pref q : Fin n} (hpref : pref ≤ q) (hq : q ∉ occ) :
    ∃ p : Fin n, firstAvailableSpot occ pref = some p ∧ p ≤ q := by
  have hsub : occ ⊆ Finset.univ.erase q := fun s hs ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ hq (heq ▸ hs), Finset.mem_univ s⟩
  have herase : firstAvailableSpot (Finset.univ.erase q) pref = some q :=
    firstAvailableSpot_eq_some_iff.mpr ⟨hpref, Finset.notMem_erase q _,
      fun s _ hslt ↦ Finset.mem_erase.mpr ⟨ne_of_lt hslt, Finset.mem_univ s⟩⟩
  exact exists_le_of_subset_of_firstAvailableSpot_eq_some hsub herase

/-- **Outcome dominance over classical linear probing**: whenever car `i` parks at spot `π` under
`classicalOutcome α`, car `i` also parks under `meteredOutcome t α` at some spot `p ≤ π`. -/
theorem meteredOutcome_le_classicalOutcome (t : ℕ) {m n : ℕ} (α : Fin m → Fin n) (i : Fin m)
    {π : Fin n} (hπ : classicalOutcome α i = some π) :
    ∃ p : Fin n, meteredOutcome t α i = some p ∧ p ≤ π := by
  induction hd : i.1 using Nat.strong_induction_on generalizing i π with
  | _ d ih =>
    subst hd
    obtain ⟨hpref_i, hnot_class_i, _⟩ := classicalOutcome_eq_some_iff.mp hπ
    by_cases hnot_met_i : π ∉ meteredOccupiedBefore t α i
    · rw [meteredOutcome_eq_firstAvailableSpot]
      exact exists_firstAvailableSpot_le_of_notMem hpref_i hnot_met_i
    · exfalso
      push Not at hnot_met_i
      obtain ⟨k, hki, _, hmk⟩ := mem_meteredOccupiedBefore.mp hnot_met_i
      have hpref_k : α k ≤ π := le_of_meteredOutcome_eq_some hmk
      have hnot_class_k : π ∉ classicalOccupiedBefore α k := fun hmem ↦
        hnot_class_i (classicalOccupiedBefore_mono α (le_of_lt hki) hmem)
      obtain ⟨π_k, hck, hπk_le⟩ : ∃ π_k : Fin n, classicalOutcome α k = some π_k ∧ π_k ≤ π := by
        rw [classicalOutcome_eq_firstAvailableSpot]
        exact exists_firstAvailableSpot_le_of_notMem hpref_k hnot_class_k
      obtain ⟨p_k, hmk', hpk_le⟩ := ih k.1 hki k hck rfl
      rw [hmk] at hmk'
      have hp_eq : π = p_k := Option.some.inj hmk'
      have hπ_eq : π_k = π := le_antisymm hπk_le (hp_eq ▸ hpk_le)
      rw [hπ_eq] at hck
      exact hnot_class_i (mem_classicalOccupiedBefore.mpr ⟨k, hki, hck⟩)

/-- **Classical-to-metered inclusion**: every rectangular `(m, n)`-parking function is a `t`-metered
`(m, n)`-parking function for every meter `t : ℕ`. -/
theorem isMeteredParkingFunction_of_isRectParkingFunction (t : ℕ) {m n : ℕ} {α : Fin m → Fin n}
    (hα : IsRectParkingFunction α) :
    IsMeteredParkingFunction t α := by
  have hall := (forall_classicalOutcome_isSome_iff α).mpr (isRectParkingFunction_iff.mp hα)
  intro i
  obtain ⟨π, hπ⟩ := Option.isSome_iff_exists.mp (hall i)
  obtain ⟨p, hp, _⟩ := meteredOutcome_le_classicalOutcome t α i hπ
  rw [hp]; rfl

/-- For every `m, n, t : ℕ`, `rectParkingFunctions m n ⊆ meteredParkingFunctions m n t`. -/
theorem rectParkingFunctions_subset_meteredParkingFunctions (m n t : ℕ) :
    rectParkingFunctions m n ⊆ meteredParkingFunctions m n t := fun _ hα ↦
  mem_meteredParkingFunctions.mpr
    (isMeteredParkingFunction_of_isRectParkingFunction t (mem_rectParkingFunctions.mp hα))

/-- Open monotonicity conjecture for metered parking counts: for all `m, n` and `t₁ < t₂`,
`mpfCount m n t₂ ≤ mpfCount m n t₁`. -/
def MeteredParkingMonotoneConjecture : Prop :=
  ∀ ⦃m n t₁ t₂ : ℕ⦄, t₁ < t₂ → mpfCount m n t₂ ≤ mpfCount m n t₁

theorem meteredParkingMonotoneConjecture_def :
    MeteredParkingMonotoneConjecture =
      ∀ ⦃m n t₁ t₂ : ℕ⦄, t₁ < t₂ → mpfCount m n t₂ ≤ mpfCount m n t₁ :=
  rfl

@[simp]
theorem meteredParkingMonotoneConjecture_iff :
    MeteredParkingMonotoneConjecture ↔
      ∀ ⦃m n t₁ t₂ : ℕ⦄, t₁ < t₂ → mpfCount m n t₂ ≤ mpfCount m n t₁ :=
  Iff.rfl

/-- Unconditional monotonicity at `t₁ = 0`: `mpfCount m n t ≤ mpfCount m n 0` for all `m, n, t`. -/
theorem mpfCount_le_zero_meter (m n t : ℕ) : mpfCount m n t ≤ mpfCount m n 0 := by
  rw [mpfCount_def, mpfCount_def, meteredParkingFunctions_zero_right]
  exact Finset.card_le_card (Finset.subset_univ _)

/-- Unconditional stabilization of `mpfCount` above `m - 1`. -/
theorem mpfCount_eq_of_sub_one_le {m n t₁ t₂ : ℕ} (ht₁ : m - 1 ≤ t₁) (ht₂ : m - 1 ≤ t₂) :
    mpfCount m n t₁ = mpfCount m n t₂ := by
  rw [mpfCount_def, mpfCount_def, meteredParkingFunctions_eq_of_ge ht₁ ht₂]

/-- Unconditional monotonicity when `m - 1 ≤ t₂`: `mpfCount m n t₂ ≤ mpfCount m n t₁`. -/
theorem mpfCount_le_of_sub_one_le {m n t₁ t₂ : ℕ} (ht₂ : m - 1 ≤ t₂) :
    mpfCount m n t₂ ≤ mpfCount m n t₁ := by
  rw [mpfCount_def, mpfCount_def, meteredParkingFunctions_eq_rectParkingFunctions ht₂]
  exact Finset.card_le_card (rectParkingFunctions_subset_meteredParkingFunctions m n t₁)


end Papers.arxiv_2406_12941
