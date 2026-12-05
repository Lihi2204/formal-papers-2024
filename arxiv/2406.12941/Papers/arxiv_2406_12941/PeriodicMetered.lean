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

public import PaperLib.Combinatorics.ParkingFunction.OutcomeFiber
public import Papers.arxiv_2406_12941.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Periodic Outcomes and Enumeration of `(n - 1)`-Metered Parking Functions

This module formalizes the structural characterization, `n`-periodic outcome law, outcome-fiber
enumeration, special-diagonal identities, and statement-discrepancy counterexamples for
`(n - 1)`-metered `(m, n)`-parking functions on zero-indexed preference tuples (`Fin m → Fin n`,
where `α i` represents preferred spot `(α i).1 + 1 ∈ {1, …, n}`), proved under standard Lean axioms.

When `m ≤ n`, the meter `t = n - 1` satisfies `m - 1 ≤ n - 1`, so `(n - 1)`-metered `(m, n)`-parking
functions coincide with rectangular `(m, n)`-parking functions. When `m = n + k` (`1 ≤ n`), after
the first `n` cars park as a classical parking function with outcome permutation `π`, all `n` spots
are full until car `0` vacates spot `π 0`, forcing car `n` to park in `π 0`, car `n + 1` to park in
`π 1`, and inductively making the entire `(n - 1)`-metered outcome periodic of period `n`.
Combining this periodic threshold structure with Spiro's outcome-fiber product formula yields an
exact enumeration of `MPF_{n + k, n}(n - 1)` over `Equiv.Perm (Fin n)`.

## Main declarations

* **Unmetered collapse for `m ≤ n`, length-`n` prefix, and single-open-spot periodicity**:
  `meteredParkingFunctions_sub_one_of_le`, `mpfCount_sub_one_of_le`,
  `prefixCars`, `meteredOutcome_prefixCars`,
  `meteredOccupiedBefore_prefixCars`,
  `meteredOutcome_sub_one_prefixCars_eq_classicalOutcome`,
  `meteredOutcome_sub_one_prefixCars_eq_some`,
  `isParkingFunction_prefixCars_of_isMeteredParkingFunction`,
  `meteredOccupiedBefore_add_eq_univ_erase`,
  `meteredOutcome_add_eq_ite`, `meteredOutcome_add_isSome_iff`,
  `meteredOutcome_add_eq_some`,
  `meteredOutcome_sub_one_eq_some_parkingOutcomePerm_mod`,
  `meteredOutcome_sub_one_periodic`,
  `meteredOutcome_sub_one_add_period`,
  `meteredOutcome_example_eleven_four_three`,
  `mem_meteredParkingFunctions_example_eleven_four_three`.
* **Rearrangement and periodic-outcome characterizations**:
  `isMeteredParkingFunction_add_sub_one_iff_parkingOutcomePerm`,
  `isMeteredParkingFunction_add_sub_one_iff`.
* **Outcome-fiber enumeration, benchmark evaluation, and diagonal specializations**:
  `mpfCount_add_sub_one_eq_sum_perm`,
  `mpfCount_add_sub_one_eq_sum_perm_symm`,
  `prod_spiroSpan_symm_eq_prod_spiroSpan_fin3`,
  `mpfCount_five_three_two`, `mpfCount_sub_one_sub_one`,
  `isMeteredParkingFunction_succ_sub_one_iff`,
  `mpfCount_succ_sub_one_eq_sum_first`.
* **Statement-discrepancy counterexamples for the outcome-span enumeration**:
  `mpfCount_five_four_three`,
  `sum_perm_spiroSpan_uninverted_five_four_three`,
  `mpfCount_five_four_three_ne_uninverted_spiro_sum`,
  `mpfCount_six_four_three`,
  `sum_perm_spiroSpan_uninverted_six_four_three`,
  `mpfCount_six_four_three_ne_uninverted_spiro_sum`,
  `no_valid_j_off_by_one_window_perm132`.

## Source correspondence

* `main.tex` (`arXiv:2406.12941v1`, Section 5):
  * Opening remark (`m ≤ n` collapse) and `n`-periodic outcome structure with `(11, 4, 3)` example:
    `meteredParkingFunctions_sub_one_of_le`, `prefixCars`,
    `meteredOccupiedBefore_add_eq_univ_erase`, `meteredOutcome_sub_one_periodic`,
    `meteredOutcome_example_eleven_four_three`.
  * `\label{thm:charn1}`: `isMeteredParkingFunction_add_sub_one_iff` and
    `isMeteredParkingFunction_add_sub_one_iff_parkingOutcomePerm`.
  * `\label{corr:nplusk}` and `(5, 3, 2)` example: `mpfCount_add_sub_one_eq_sum_perm`,
    `mpfCount_add_sub_one_eq_sum_perm_symm`, `mpfCount_five_three_two`.
  * Closing remarks connecting `mpf_{n - 1, n}(n - 1)` (`A007334`) and `mpf_{n + 1, n}(n - 1)`
    (`A328694`): `mpfCount_sub_one_sub_one`,
    `isMeteredParkingFunction_succ_sub_one_iff`, `mpfCount_succ_sub_one_eq_sum_first`.

## Formalization Notes

1. `\label{corr:nplusk}`: two statement discrepancies occur in the displayed formula for
   `mpf_{n + k, n}(n - 1)`:
   * First, `L_i(π)` is written with `N ∈ {i - j, i - j + 1, …, i - 1, i}` (which has `j + 1`
     indices and reaches `0 ∉ [n]` when `j = i`) instead of the `j`-element contiguous window
     `{i - j + 1, …, i}` (`spiroSpan`). Even restricting `N` to `[n]`, at `n = 3`, `π = 132`, and
     `i = 3`, no `j ∈ {1, 2, 3}` satisfies `∀ N ∈ {3 - j, …, 3}, π_N ≤ π_3` because `N = 2`
     (`π_2 = 3 > 2 = π_3`) belongs to the window for every `j ∈ {1, 2, 3}`
     (`no_valid_j_off_by_one_window_perm132`), whereas the paper's worked `(5, 3, 2)` table
     evaluates `L_3(132) = 1` using `{i - j + 1, …, i}`.
   * Second, when `π` denotes the car-to-spot outcome permutation (`π_c` = spot occupied by car
     `c`, so the tail factor is `∏_{j = 1}^k π_{j mod n}`), Spiro's classical outcome-fiber count is
     `∏_{s = 1}^n L_s(π⁻¹)` (`∏ s : Fin n, spiroSpan π.symm s`), not `∏_{i = 1}^n L_i(π)`. For
     `n ≤ 3` the two products coincide on every permutation
     (`prod_spiroSpan_symm_eq_prod_spiroSpan_fin3`), masking the discrepancy in the `(5, 3, 2)`
     example; at `n = 4`, however, `mpf_{5, 4}(3) = 257` (matching `\label{tab:n1}`) whereas the
     uninverted `spiroSpan π` sum evaluates to `256`
     (`mpfCount_five_four_three_ne_uninverted_spiro_sum`), and `mpf_{6, 4}(3) = 540` whereas the
     uninverted sum evaluates to `543` (`mpfCount_six_four_three_ne_uninverted_spiro_sum`). Both
     repaired forms (`mpfCount_add_sub_one_eq_sum_perm` using `spiroSpan π.symm` and
     `mpfCount_add_sub_one_eq_sum_perm_symm` reindexed by `σ = π.symm`) hold for all `1 ≤ n` and
     `k : ℕ`.
-/

@[expose] public section

namespace Papers.arxiv_2406_12941

open Combinatorics

/-! ### Unmetered collapse for `m ≤ n`, length-`n` prefix, and single-open-spot periodicity -/

/-- When `m ≤ n`, the `(n - 1)`-metered `(m, n)`-parking functions coincide with the unmetered
rectangular `(m, n)`-parking functions `rectParkingFunctions m n`. -/
theorem meteredParkingFunctions_sub_one_of_le {m n : ℕ} (hmn : m ≤ n) :
    meteredParkingFunctions m n (n - 1) = rectParkingFunctions m n :=
  meteredParkingFunctions_eq_rectParkingFunctions (Nat.sub_le_sub_right hmn 1)

/-- When `m ≤ n`, `mpfCount m n (n - 1)` equals `(rectParkingFunctions m n).card`. -/
theorem mpfCount_sub_one_of_le {m n : ℕ} (hmn : m ≤ n) :
    mpfCount m n (n - 1) = (rectParkingFunctions m n).card := by
  rw [mpfCount_def, meteredParkingFunctions_sub_one_of_le hmn]

/-- The length-`n` prefix `Fin n → Fin n` of a preference tuple `α : Fin (n + k) → Fin n`, recording
the preferences of the first `n` cars. -/
def prefixCars {n k : ℕ} (α : Fin (n + k) → Fin n) : Fin n → Fin n :=
  fun i ↦ α (Fin.castAdd k i)

theorem prefixCars_def {n k : ℕ} (α : Fin (n + k) → Fin n) :
    prefixCars α = fun i ↦ α (Fin.castAdd k i) :=
  rfl

@[simp, grind =]
theorem prefixCars_apply {n k : ℕ} (α : Fin (n + k) → Fin n) (i : Fin n) :
    prefixCars α i = α (Fin.castAdd k i) :=
  rfl

@[simp, grind =]
theorem meteredOutcome_prefixCars (t : ℕ) {n k : ℕ} (α : Fin (n + k) → Fin n) (i : Fin n) :
    meteredOutcome t (prefixCars α) i = meteredOutcome t α (Fin.castAdd k i) := by
  have hcomp : prefixCars α = α ∘ Fin.castLE (Nat.le_add_right n k) :=
    funext fun j ↦ congrArg α (Fin.ext rfl)
  rw [hcomp, meteredOutcome_castLE]
  exact congrArg (meteredOutcome t α) (Fin.ext rfl)

@[simp, grind =]
theorem meteredOccupiedBefore_prefixCars (t : ℕ) {n k : ℕ} (α : Fin (n + k) → Fin n) (i : Fin n) :
    meteredOccupiedBefore t (prefixCars α) i =
      meteredOccupiedBefore t α (Fin.castAdd k i) := by
  have hcomp : prefixCars α = α ∘ Fin.castLE (Nat.le_add_right n k) :=
    funext fun j ↦ congrArg α (Fin.ext rfl)
  rw [hcomp, meteredOccupiedBefore_castLE]
  exact congrArg (meteredOccupiedBefore t α) (Fin.ext rfl)

/-- On the first `n` cars, `(n - 1)`-metered parking coincides with classical unmetered sequential
parking. -/
theorem meteredOutcome_sub_one_prefixCars_eq_classicalOutcome {n k : ℕ}
    (α : Fin (n + k) → Fin n) :
    meteredOutcome (n - 1) (prefixCars α) = classicalOutcome (prefixCars α) :=
  meteredOutcome_eq_classicalOutcome_of_le (le_refl (n - 1)) (prefixCars α)

/-- When `prefixCars α` is a classical parking function, its `(n - 1)`-metered outcome on car
`i : Fin n` is `some (parkingOutcomePerm (prefixCars α) hpref i)`. -/
@[grind =]
theorem meteredOutcome_sub_one_prefixCars_eq_some {n k : ℕ} {α : Fin (n + k) → Fin n}
    (hpref : IsParkingFunction (prefixCars α)) (i : Fin n) :
    meteredOutcome (n - 1) (prefixCars α) i =
      some (parkingOutcomePerm (prefixCars α) hpref i) := by
  rw [meteredOutcome_sub_one_prefixCars_eq_classicalOutcome,
    classicalOutcome_eq_some_parkingOutcomePerm]

/-- Restricting any `(n - 1)`-metered `(n + k, n)`-parking function to its first `n` cars produces a
classical parking function of length `n`. -/
theorem isParkingFunction_prefixCars_of_isMeteredParkingFunction {n k : ℕ}
    {α : Fin (n + k) → Fin n} (hα : IsMeteredParkingFunction (n - 1) α) :
    IsParkingFunction (prefixCars α) := by
  have hcomp : prefixCars α = α ∘ Fin.castLE (Nat.le_add_right n k) :=
    funext fun j ↦ congrArg α (Fin.ext rfl)
  rw [hcomp, ← isRectParkingFunction_same_iff,
    ← isMeteredParkingFunction_iff_isRectParkingFunction_of_le (le_refl (n - 1))]
  exact isMeteredParkingFunction_castLE (Nat.le_add_right n k) hα

private lemma firstAvailableSpot_univ_erase_eq_ite {n : ℕ} (q pref : Fin n) :
    firstAvailableSpot (Finset.univ.erase q) pref =
      if pref ≤ q then some q else none := by
  split_ifs with hle
  · exact firstAvailableSpot_eq_some_iff.mpr ⟨hle, Finset.notMem_erase q Finset.univ,
      fun s _ hslt ↦ Finset.mem_erase.mpr ⟨ne_of_lt hslt, Finset.mem_univ s⟩⟩
  · exact firstAvailableSpot_eq_none_iff.mpr fun s hps ↦
      Finset.mem_erase.mpr ⟨ne_of_gt (lt_of_lt_of_le (lt_of_not_ge hle) hps), Finset.mem_univ s⟩

private lemma exists_window_car_mod_eq_iff {n k r : ℕ} (hn : 1 ≤ n) (hr : r < k) (s : Fin n) :
    (∃ c : Fin (n + k), c.1 < n + r ∧ n + r ≤ c.1 + (n - 1) ∧
      (⟨c.1 % n, Nat.mod_lt _ hn⟩ : Fin n) = s) ↔
      s ≠ ⟨r % n, Nat.mod_lt _ hn⟩ := by
  have hdiv : n * (r / n) + r % n = r := Nat.div_add_mod r n
  have hrem_lt : r % n < n := Nat.mod_lt r hn
  constructor
  · rintro ⟨c, hlt, hwin, hmod⟩ rfl
    have hc_mod : c.1 % n = r % n := congrArg Fin.val hmod
    let d : ℕ := c.1 - r
    have hd_lo : 1 ≤ d := by omega
    have hd_hi : d < n := by omega
    by_cases hsum : r % n + d < n
    · have hc_eq : c.1 = (r % n + d) + n * (r / n) := by omega
      have hm : c.1 % n = r % n + d := by
        rw [hc_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsum]
      omega
    · have hsub_lt : r % n + d - n < n := by omega
      have hmul : n * (r / n + 1) = n * (r / n) + n := Nat.mul_succ n (r / n)
      have hc_eq : c.1 = (r % n + d - n) + n * (r / n + 1) := by omega
      have hm : c.1 % n = r % n + d - n := by
        rw [hc_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsub_lt]
      omega
  · intro hne
    have hne_val : s.1 ≠ r % n := fun h ↦ hne (Fin.ext h)
    have hs_lt : s.1 < n := s.2
    by_cases hcmp : r % n < s.1
    · let cval : ℕ := r + (s.1 - r % n)
      let c : Fin (n + k) := ⟨cval, by omega⟩
      refine ⟨c, by dsimp [c, cval]; omega, by dsimp [c, cval]; omega, Fin.ext ?_⟩
      dsimp only
      have hc_eq : c.1 = s.1 + n * (r / n) := by dsimp [c, cval]; omega
      rw [hc_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs_lt]
    · let cval : ℕ := r + (n + s.1 - r % n)
      let c : Fin (n + k) := ⟨cval, by omega⟩
      have hmul : n * (r / n + 1) = n * (r / n) + n := Nat.mul_succ n (r / n)
      refine ⟨c, by dsimp [c, cval]; omega, by dsimp [c, cval]; omega, Fin.ext ?_⟩
      dsimp only
      have hc_eq : c.1 = s.1 + n * (r / n + 1) := by dsimp [c, cval]; omega
      rw [hc_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs_lt]

private lemma meteredOccupiedBefore_add_of_prev_outcomes {n k r : ℕ} (hn : 1 ≤ n) (hr : r < k)
    {α : Fin (n + k) → Fin n} (π : Equiv.Perm (Fin n))
    (hprev : ∀ c : Fin (n + k), c.1 < n + r →
      meteredOutcome (n - 1) α c = some (π ⟨c.1 % n, Nat.mod_lt _ hn⟩)) :
    meteredOccupiedBefore (n - 1) α ⟨n + r, by omega⟩ =
      Finset.univ.erase (π ⟨r % n, Nat.mod_lt _ hn⟩) := by
  ext p
  simp only [mem_meteredOccupiedBefore, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨c, hlt, hwin, hcp⟩
    rw [hprev c hlt, Option.some.injEq] at hcp
    have hne := (exists_window_car_mod_eq_iff (k := k) hn hr (π.symm p)).mp
      ⟨c, hlt, hwin, by rw [← hcp, Equiv.symm_apply_apply]⟩
    intro hp_eq
    exact hne (by rw [hp_eq, Equiv.symm_apply_apply])
  · intro hp_ne
    have hsymm_ne : π.symm p ≠ ⟨r % n, Nat.mod_lt _ hn⟩ := fun h ↦
      hp_ne (by rw [← π.apply_symm_apply p, h])
    obtain ⟨c, hlt, hwin, hcmod⟩ :=
      (exists_window_car_mod_eq_iff (k := k) hn hr (π.symm p)).mpr hsymm_ne
    refine ⟨c, hlt, hwin, ?_⟩
    rw [hprev c hlt, hcmod, Equiv.apply_symm_apply]

private lemma meteredOutcome_eq_some_mod_of_tail {n k B : ℕ} (hn : 1 ≤ n)
    {α : Fin (n + k) → Fin n} (hpref : IsParkingFunction (prefixCars α))
    (htail : ∀ {j : ℕ}, j < B → (hjk : j < k) →
      meteredOutcome (n - 1) α ⟨n + j, by omega⟩ =
        some (parkingOutcomePerm (prefixCars α) hpref ⟨j % n, Nat.mod_lt _ hn⟩))
    (c : Fin (n + k)) (hc : c.1 < n + B) :
    meteredOutcome (n - 1) α c =
      some (parkingOutcomePerm (prefixCars α) hpref ⟨c.1 % n, Nat.mod_lt _ hn⟩) := by
  by_cases hcn : c.1 < n
  · let i : Fin n := ⟨c.1, hcn⟩
    have hlhs : meteredOutcome (n - 1) α c =
        some (parkingOutcomePerm (prefixCars α) hpref i) := by
      have hcast : c = Fin.castAdd k i := Fin.ext rfl
      rw [hcast, ← meteredOutcome_prefixCars, meteredOutcome_sub_one_prefixCars_eq_some hpref]
    have hmod : i = ⟨c.1 % n, Nat.mod_lt _ hn⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hcn).symm
    exact hlhs.trans (congrArg (fun x ↦ some (parkingOutcomePerm (prefixCars α) hpref x)) hmod)
  · let j : ℕ := c.1 - n
    have hj_lt : j < B := by omega
    have hjk : j < k := by omega
    have hlhs : meteredOutcome (n - 1) α c =
        some (parkingOutcomePerm (prefixCars α) hpref ⟨j % n, Nat.mod_lt _ hn⟩) := by
      have hc_eq : c = ⟨n + j, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      rw [hc_eq]
      exact htail hj_lt hjk
    have hmod : (⟨j % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨c.1 % n, Nat.mod_lt _ hn⟩ := by
      apply Fin.ext
      dsimp only
      have hcj : c.1 = j + n * 1 := by omega
      rw [hcj, Nat.add_mul_mod_self_left]
    exact hlhs.trans (congrArg (fun x ↦ some (parkingOutcomePerm (prefixCars α) hpref x)) hmod)

/-- **Periodic outcome on tail cars under prefix-outcome bounds**: if `1 ≤ n`, `prefixCars α` is a
classical parking function with outcome permutation `π = parkingOutcomePerm (prefixCars α) hpref`,
and every tail car `n + j` (`j ≤ r`, `r < k`) prefers a spot at most `π (j mod n)`, then car `n + r`
parks in spot `π (r mod n)`. -/
theorem meteredOutcome_add_eq_some {n k : ℕ} (hn : 1 ≤ n) {α : Fin (n + k) → Fin n}
    (hpref : IsParkingFunction (prefixCars α)) {r : ℕ} (hr : r < k)
    (hle : ∀ (j : ℕ) (hj : j ≤ r),
      α ⟨n + j, by omega⟩ ≤
        parkingOutcomePerm (prefixCars α) hpref ⟨j % n, Nat.mod_lt _ hn⟩) :
    meteredOutcome (n - 1) α ⟨n + r, by omega⟩ =
      some (parkingOutcomePerm (prefixCars α) hpref ⟨r % n, Nat.mod_lt _ hn⟩) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    have hocc : meteredOccupiedBefore (n - 1) α ⟨n + r, by omega⟩ =
        Finset.univ.erase (parkingOutcomePerm (prefixCars α) hpref ⟨r % n, Nat.mod_lt _ hn⟩) :=
      meteredOccupiedBefore_add_of_prev_outcomes hn hr (parkingOutcomePerm (prefixCars α) hpref)
        (meteredOutcome_eq_some_mod_of_tail hn hpref fun {j} hj hjk ↦
          ih j hj hjk fun j' hj' ↦ hle j' (hj'.trans (le_of_lt hj)))
    have hle_r := hle r le_rfl
    rw [meteredOutcome_eq_firstAvailableSpot, hocc, firstAvailableSpot_univ_erase_eq_ite]
    simp only [hle_r, ↓reduceIte]

/-- **Single-open-spot lemma for `(n - 1)`-metered parking**: if `1 ≤ n`, `prefixCars α` is a
classical parking function with outcome permutation `π = parkingOutcomePerm (prefixCars α) hpref`,
and every earlier tail car `n + j` (`j < r`, `r < k`) prefers a spot at most `π (j mod n)`, then
when car `n + r` arrives the `n - 1` active cars occupy every spot on the street except
`π (r mod n)`. -/
theorem meteredOccupiedBefore_add_eq_univ_erase {n k : ℕ} (hn : 1 ≤ n) {α : Fin (n + k) → Fin n}
    (hpref : IsParkingFunction (prefixCars α)) {r : ℕ} (hr : r < k)
    (hprev : ∀ (j : ℕ) (hj : j < r),
      α ⟨n + j, by omega⟩ ≤
        parkingOutcomePerm (prefixCars α) hpref ⟨j % n, Nat.mod_lt _ hn⟩) :
    meteredOccupiedBefore (n - 1) α ⟨n + r, by omega⟩ =
      Finset.univ.erase (parkingOutcomePerm (prefixCars α) hpref ⟨r % n, Nat.mod_lt _ hn⟩) :=
  meteredOccupiedBefore_add_of_prev_outcomes hn hr (parkingOutcomePerm (prefixCars α) hpref)
    (meteredOutcome_eq_some_mod_of_tail hn hpref fun hj hjk ↦
      meteredOutcome_add_eq_some hn hpref hjk fun j' hj' ↦ hprev j' (lt_of_le_of_lt hj' hj))

/-- Under the hypotheses of `meteredOccupiedBefore_add_eq_univ_erase`, car `n + r` parks in
`some (π (r mod n))` if `α (n + r) ≤ π (r mod n)` and fails (`none`) otherwise. -/
theorem meteredOutcome_add_eq_ite {n k : ℕ} (hn : 1 ≤ n) {α : Fin (n + k) → Fin n}
    (hpref : IsParkingFunction (prefixCars α)) {r : ℕ} (hr : r < k)
    (hprev : ∀ (j : ℕ) (hj : j < r),
      α ⟨n + j, by omega⟩ ≤
        parkingOutcomePerm (prefixCars α) hpref ⟨j % n, Nat.mod_lt _ hn⟩) :
    meteredOutcome (n - 1) α ⟨n + r, by omega⟩ =
      if α ⟨n + r, by omega⟩ ≤
          parkingOutcomePerm (prefixCars α) hpref ⟨r % n, Nat.mod_lt _ hn⟩ then
        some (parkingOutcomePerm (prefixCars α) hpref ⟨r % n, Nat.mod_lt _ hn⟩)
      else
        none := by
  rw [meteredOutcome_eq_firstAvailableSpot,
    meteredOccupiedBefore_add_eq_univ_erase hn hpref hr hprev,
    firstAvailableSpot_univ_erase_eq_ite]

/-- Under the hypotheses of `meteredOccupiedBefore_add_eq_univ_erase`, car `n + r` succeeds in
parking if and only if `α (n + r) ≤ π (r mod n)`. -/
theorem meteredOutcome_add_isSome_iff {n k : ℕ} (hn : 1 ≤ n) {α : Fin (n + k) → Fin n}
    (hpref : IsParkingFunction (prefixCars α)) {r : ℕ} (hr : r < k)
    (hprev : ∀ (j : ℕ) (hj : j < r),
      α ⟨n + j, by omega⟩ ≤
        parkingOutcomePerm (prefixCars α) hpref ⟨j % n, Nat.mod_lt _ hn⟩) :
    (meteredOutcome (n - 1) α ⟨n + r, by omega⟩).isSome ↔
      α ⟨n + r, by omega⟩ ≤
        parkingOutcomePerm (prefixCars α) hpref ⟨r % n, Nat.mod_lt _ hn⟩ := by
  rw [meteredOutcome_add_eq_ite hn hpref hr hprev]
  split_ifs with hle <;> simp [hle]

private lemma tail_le_parkingOutcomePerm_of_isMetered {n k : ℕ} (hn : 1 ≤ n)
    {α : Fin (n + k) → Fin n} (hα : IsMeteredParkingFunction (n - 1) α) {r : ℕ} (hr : r < k) :
    α ⟨n + r, by omega⟩ ≤
      parkingOutcomePerm (prefixCars α)
        (isParkingFunction_prefixCars_of_isMeteredParkingFunction hα)
        ⟨r % n, Nat.mod_lt _ hn⟩ := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    have his := hα ⟨n + r, by omega⟩
    rwa [meteredOutcome_add_isSome_iff hn
      (isParkingFunction_prefixCars_of_isMeteredParkingFunction hα) hr
      (fun j hj ↦ ih j hj (lt_trans hj hr))] at his

/-- For any `(n - 1)`-metered `(n + k, n)`-parking function `α` (`1 ≤ n`), every car `idx` parks in
`parkingOutcomePerm (prefixCars α) _ (idx mod n)`. -/
theorem meteredOutcome_sub_one_eq_some_parkingOutcomePerm_mod {n k : ℕ} (hn : 1 ≤ n)
    {α : Fin (n + k) → Fin n} (hα : IsMeteredParkingFunction (n - 1) α) (idx : Fin (n + k)) :
    meteredOutcome (n - 1) α idx =
      some (parkingOutcomePerm (prefixCars α)
        (isParkingFunction_prefixCars_of_isMeteredParkingFunction hα)
        ⟨idx.1 % n, Nat.mod_lt _ hn⟩) :=
  meteredOutcome_eq_some_mod_of_tail hn
    (isParkingFunction_prefixCars_of_isMeteredParkingFunction hα)
    (fun _ hjk ↦ meteredOutcome_add_eq_some hn _ hjk fun _ hj' ↦
      tail_le_parkingOutcomePerm_of_isMetered hn hα (lt_of_le_of_lt hj' hjk))
    idx idx.2

/-- **Full `n`-periodicity of `(n - 1)`-metered parking outcomes**: if `1 ≤ n` and `α` is an
`(n - 1)`-metered `(n + k, n)`-parking function, then `meteredOutcome (n - 1) α` repeats the outcome
of `prefixCars α` modulo `n` at every car `idx : Fin (n + k)`. -/
theorem meteredOutcome_sub_one_periodic {n k : ℕ} (hn : 1 ≤ n) {α : Fin (n + k) → Fin n}
    (hα : IsMeteredParkingFunction (n - 1) α) (idx : Fin (n + k)) :
    meteredOutcome (n - 1) α idx =
      meteredOutcome (n - 1) (prefixCars α) ⟨idx.1 % n, Nat.mod_lt _ hn⟩ := by
  rw [meteredOutcome_sub_one_eq_some_parkingOutcomePerm_mod hn hα idx,
    meteredOutcome_sub_one_prefixCars_eq_some
      (isParkingFunction_prefixCars_of_isMeteredParkingFunction hα)]

/-- Shift-by-`n` periodicity of `meteredOutcome (n - 1) α` for any `(n - 1)`-metered
`(n + k, n)`-parking function `α` (`1 ≤ n`). -/
theorem meteredOutcome_sub_one_add_period {n k : ℕ} (hn : 1 ≤ n) {α : Fin (n + k) → Fin n}
    (hα : IsMeteredParkingFunction (n - 1) α) {i : ℕ} (hi : i + n < n + k) :
    meteredOutcome (n - 1) α ⟨i + n, hi⟩ = meteredOutcome (n - 1) α ⟨i, by omega⟩ := by
  rw [meteredOutcome_sub_one_periodic hn hα ⟨i + n, hi⟩,
    meteredOutcome_sub_one_periodic hn hα ⟨i, by omega⟩]
  congr 1
  apply Fin.ext
  dsimp
  have heq : i + n = i + n * 1 := by omega
  rw [heq, Nat.add_mul_mod_self_left]

/-- Concrete periodic-outcome verification at `n = 4, t = 3, m = 11`: the zero-indexed preference
tuple `![1, 3, 1, 0, 0, 2, 1, 0, 1, 2, 2]` (representing `(2, 4, 2, 1, 1, 3, 2, 1, 2, 3, 3)`) has
`3`-metered outcome `some ∘ ![1, 3, 2, 0, 1, 3, 2, 0, 1, 3, 2]` (two copies of `(2, 4, 3, 1)`
followed by `(2, 4, 3)`). -/
theorem meteredOutcome_example_eleven_four_three :
    meteredOutcome 3 (![1, 3, 1, 0, 0, 2, 1, 0, 1, 2, 2] : Fin 11 → Fin 4) =
      some ∘ (![1, 3, 2, 0, 1, 3, 2, 0, 1, 3, 2] : Fin 11 → Fin 4) := by
  funext i
  fin_cases i <;> decide

/-- The benchmark tuple `![1, 3, 1, 0, 0, 2, 1, 0, 1, 2, 2]` belongs to
`meteredParkingFunctions 11 4 3`. -/
theorem mem_meteredParkingFunctions_example_eleven_four_three :
    (![1, 3, 1, 0, 0, 2, 1, 0, 1, 2, 2] : Fin 11 → Fin 4) ∈
      meteredParkingFunctions 11 4 3 := by
  rw [mem_meteredParkingFunctions, isMeteredParkingFunction_iff,
    meteredOutcome_example_eleven_four_three]
  intro i
  rfl

/-! ### Rearrangement and periodic-outcome characterizations -/

/-- **Characterization of `(n - 1)`-metered `(n + k, n)`-parking functions via
`parkingOutcomePerm`**: for `1 ≤ n` and any `k : ℕ`, `α : Fin (n + k) → Fin n` is an
`(n - 1)`-metered parking function if and only if `prefixCars α` is a classical parking function and
every tail entry `α (n + r)` is bounded above by the spot `parkingOutcomePerm (prefixCars α) hpref`
at `r mod n`. -/
theorem isMeteredParkingFunction_add_sub_one_iff_parkingOutcomePerm {n k : ℕ} (hn : 1 ≤ n)
    (α : Fin (n + k) → Fin n) :
    IsMeteredParkingFunction (n - 1) α ↔
      ∃ hpref : IsParkingFunction (prefixCars α),
        ∀ r : Fin k,
          α ⟨n + r.1, by omega⟩ ≤
            parkingOutcomePerm (prefixCars α) hpref ⟨r.1 % n, Nat.mod_lt _ hn⟩ := by
  constructor
  · intro hα
    exact ⟨isParkingFunction_prefixCars_of_isMeteredParkingFunction hα,
      fun r ↦ tail_le_parkingOutcomePerm_of_isMetered hn hα r.2⟩
  · rintro ⟨hpref, htail⟩
    rw [isMeteredParkingFunction_iff]
    intro idx
    by_cases hlt : idx.1 < n
    · have hcast : idx = Fin.castAdd k ⟨idx.1, hlt⟩ := Fin.ext rfl
      rw [hcast, ← meteredOutcome_prefixCars, meteredOutcome_sub_one_prefixCars_eq_some hpref]
      rfl
    · let r : Fin k := ⟨idx.1 - n, by omega⟩
      have hidx : idx = ⟨n + r.1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
      rw [hidx, meteredOutcome_add_eq_some hn hpref r.2 fun j hj ↦
        htail ⟨j, lt_of_le_of_lt hj r.2⟩]
      rfl

/-- **Rearrangement and periodic-outcome characterization of `(n - 1)`-metered `(n + k, n)`-parking
functions**: for `1 ≤ n` and any `k : ℕ` (in particular for `0 < k`), `α : Fin (n + k) → Fin n` is
an `(n - 1)`-metered parking function if and only if the nondecreasing rearrangement of
`prefixCars α` satisfies `(prefixCars α) (Tuple.sort (prefixCars α) i) ≤ i` for all `i : Fin n` and
each tail coordinate `α (n + r)` is bounded above by the `(n - 1)`-metered prefix outcome at
`r mod n`. -/
theorem isMeteredParkingFunction_add_sub_one_iff {n k : ℕ} (hn : 1 ≤ n)
    (α : Fin (n + k) → Fin n) :
    IsMeteredParkingFunction (n - 1) α ↔
      (∀ i : Fin n, prefixCars α (Tuple.sort (prefixCars α) i) ≤ i) ∧
        ∀ r : Fin k, ∃ p : Fin n,
          meteredOutcome (n - 1) (prefixCars α) ⟨r.1 % n, Nat.mod_lt _ hn⟩ = some p ∧
            α ⟨n + r.1, by omega⟩ ≤ p := by
  rw [isMeteredParkingFunction_add_sub_one_iff_parkingOutcomePerm hn α]
  constructor
  · rintro ⟨hpref, htail⟩
    refine ⟨(isParkingFunction_iff_comp_sort_le (prefixCars α)).mp hpref, fun r ↦ ?_⟩
    refine ⟨parkingOutcomePerm (prefixCars α) hpref ⟨r.1 % n, Nat.mod_lt _ hn⟩, ?_, htail r⟩
    exact meteredOutcome_sub_one_prefixCars_eq_some hpref ⟨r.1 % n, Nat.mod_lt _ hn⟩
  · rintro ⟨hsort, htail⟩
    have hpref : IsParkingFunction (prefixCars α) :=
      (isParkingFunction_iff_comp_sort_le (prefixCars α)).mpr hsort
    refine ⟨hpref, fun r ↦ ?_⟩
    obtain ⟨p, hp, hle⟩ := htail r
    rw [meteredOutcome_sub_one_prefixCars_eq_some hpref] at hp
    exact Option.some.inj hp ▸ hle

/-! ### Outcome-fiber enumeration, benchmark evaluation, and diagonal specializations -/

/-- **Outcome-fiber enumeration of `(n - 1)`-metered `(n + k, n)`-parking functions**: for `1 ≤ n`
and any `k : ℕ` (in particular `0 < k`), partitioning `MPF_{n + k, n}(n - 1)` by the outcome
permutation `π : Equiv.Perm (Fin n)` of the first `n` cars yields
`mpfCount (n + k) n (n - 1) = ∑ π, (∏ s, spiroSpan π.symm s) * ∏ j : Fin k, ((π (j mod n)).1 + 1)`.
-/
theorem mpfCount_add_sub_one_eq_sum_perm {n k : ℕ} (hn : 1 ≤ n) :
    mpfCount (n + k) n (n - 1) =
      ∑ π : Equiv.Perm (Fin n),
        (∏ s : Fin n, spiroSpan π.symm s) *
          ∏ j : Fin k, ((π ⟨j.1 % n, Nat.mod_lt _ hn⟩).1 + 1) := by
  classical
  let S := meteredParkingFunctions (n + k) n (n - 1)
  let outPerm : {α // α ∈ S} → Equiv.Perm (Fin n) := fun α ↦
    parkingOutcomePerm (prefixCars α.1)
      (isParkingFunction_prefixCars_of_isMeteredParkingFunction
        (mem_meteredParkingFunctions.mp α.2))
  have hpart : S.card =
      ∑ π : Equiv.Perm (Fin n), (S.attach.filter fun α ↦ outPerm α = π).card := by
    rw [← Finset.card_attach (s := S)]
    exact Finset.card_eq_sum_card_fiberwise
      (f := outPerm) (s := S.attach) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  rw [mpfCount_def, hpart]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  let Pπ := (parkingFunctions n).attach.filter fun x ↦
    parkingOutcomePerm x.1 (mem_parkingFunctions.mp x.2) = π
  let Tπ : Finset (Fin k → Fin n) :=
    Fintype.piFinset fun j : Fin k ↦ Finset.Iic (π ⟨j.1 % n, Nat.mod_lt _ hn⟩)
  have hbij : (S.attach.filter fun α ↦ outPerm α = π).card = (Pπ ×ˢ Tπ).card := by
    refine Finset.card_bij
      (fun α _ ↦
        (⟨prefixCars α.1, mem_parkingFunctions.mpr
            (isParkingFunction_prefixCars_of_isMeteredParkingFunction
              (mem_meteredParkingFunctions.mp α.2))⟩,
          fun j : Fin k ↦ α.1 ⟨n + j.1, by omega⟩))
      (fun α hα ↦ ?_)
      (fun α₁ _ α₂ _ heq ↦ ?_)
      (fun yz hyz ↦ ?_)
    · have hπ : outPerm α = π := (Finset.mem_filter.mp hα).2
      have hmet : IsMeteredParkingFunction (n - 1) α.1 := mem_meteredParkingFunctions.mp α.2
      obtain ⟨_, htail⟩ := (isMeteredParkingFunction_add_sub_one_iff_parkingOutcomePerm hn α.1).mp
        hmet
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hπ⟩,
        Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Iic.mpr ?_⟩
      exact hπ ▸ htail j
    · have h1 := congrArg (fun p ↦ p.1.1) heq
      have h2 := congrArg Prod.snd heq
      apply Subtype.ext
      funext idx
      by_cases hlt : idx.1 < n
      · have hcast : idx = Fin.castAdd k ⟨idx.1, hlt⟩ := Fin.ext rfl
        rw [hcast]
        exact congrFun h1 ⟨idx.1, hlt⟩
      · let j : Fin k := ⟨idx.1 - n, by omega⟩
        have hidx : idx = ⟨n + j.1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        rw [hidx]
        exact congrFun h2 j
    · rcases yz with ⟨y, z⟩
      obtain ⟨hyP, hzT⟩ := Finset.mem_product.mp hyz
      have hy_pf : IsParkingFunction y.1 := mem_parkingFunctions.mp y.2
      have hy_π : parkingOutcomePerm y.1 hy_pf = π := (Finset.mem_filter.mp hyP).2
      let α : Fin (n + k) → Fin n := Fin.append y.1 z
      have hpref_eq : prefixCars α = y.1 := by
        funext i
        simp [prefixCars_apply, α]
      have htail_eq : ∀ j : Fin k, α ⟨n + j.1, by omega⟩ = z j := fun j ↦ by
        have hnat : (⟨n + j.1, by omega⟩ : Fin (n + k)) = Fin.natAdd n j := Fin.ext rfl
        rw [hnat]
        simp [α]
      have hα_pf : IsParkingFunction (prefixCars α) := hpref_eq ▸ hy_pf
      have hα_π : parkingOutcomePerm (prefixCars α) hα_pf = π := by
        rw [parkingOutcomePerm_eq_iff]
        intro i
        rw [hpref_eq]
        exact (parkingOutcomePerm_eq_iff y.1 hy_pf π).mp hy_π i
      have hα_met : IsMeteredParkingFunction (n - 1) α := by
        refine (isMeteredParkingFunction_add_sub_one_iff_parkingOutcomePerm hn α).mpr ⟨hα_pf, ?_⟩
        intro j
        rw [htail_eq j, hα_π]
        exact Finset.mem_Iic.mp (Fintype.mem_piFinset.mp hzT j)
      have hα_S : α ∈ S := mem_meteredParkingFunctions.mpr hα_met
      refine ⟨⟨α, hα_S⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hα_π⟩, ?_⟩
      exact Prod.ext (Subtype.ext hpref_eq) (funext htail_eq)
  have hTcard : Tπ.card = ∏ j : Fin k, ((π ⟨j.1 % n, Nat.mod_lt _ hn⟩).1 + 1) := by
    rw [Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun j _ ↦ Fin.card_Iic (π ⟨j.1 % n, Nat.mod_lt _ hn⟩)
  rw [hbij, Finset.card_product, card_parkingFunctions_outcome_eq π, hTcard]

/-- Reindexed outcome-fiber enumeration of `mpfCount (n + k) n (n - 1)` summing over the spot-to-car
assignment permutation `σ = π.symm : Equiv.Perm (Fin n)`. -/
theorem mpfCount_add_sub_one_eq_sum_perm_symm {n k : ℕ} (hn : 1 ≤ n) :
    mpfCount (n + k) n (n - 1) =
      ∑ σ : Equiv.Perm (Fin n),
        (∏ s : Fin n, spiroSpan σ s) *
          ∏ j : Fin k, ((σ.symm ⟨j.1 % n, Nat.mod_lt _ hn⟩).1 + 1) := by
  rw [mpfCount_add_sub_one_eq_sum_perm hn]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun π ↦ ?_
  simp only [Equiv.inv_apply, Equiv.Perm.inv_def, Equiv.symm_symm]

/-- On `Fin 3`, every permutation `π` satisfies
`∏ s : Fin 3, spiroSpan π.symm s = ∏ s : Fin 3, spiroSpan π s` (because the four involutions satisfy
`π.symm = π` and both `3`-cycles have span product `2`). -/
theorem prod_spiroSpan_symm_eq_prod_spiroSpan_fin3 (π : Equiv.Perm (Fin 3)) :
    (∏ s : Fin 3, spiroSpan π.symm s) = ∏ s : Fin 3, spiroSpan π s := by
  have hall : ∀ σ : Equiv.Perm (Fin 3),
      (∏ s : Fin 3, spiroSpan σ.symm s) = ∏ s : Fin 3, spiroSpan σ s := by
    decide
  exact hall π

/-- Worked enumeration benchmark (`n = 3, m = 5, t = 2`): `mpfCount 5 3 2 = 48`. -/
theorem mpfCount_five_three_two : mpfCount 5 3 2 = 48 := by
  rw [mpfCount_add_sub_one_eq_sum_perm (n := 3) (k := 2) (by decide)]
  decide

/-- **Subdiagonal enumeration (`m = n - 1, t = n - 1`)**: for `2 ≤ n`, the number of
`(n - 1)`-metered `(n - 1, n)`-parking functions is `2 * (n + 1) ^ (n - 2)` (matching the count of
rectangular `(n - 1, n)`-parking functions). -/
theorem mpfCount_sub_one_sub_one {n : ℕ} (hn : 2 ≤ n) :
    mpfCount (n - 1) n (n - 1) = 2 * (n + 1) ^ (n - 2) := by
  rw [mpfCount_sub_one_of_le (Nat.sub_le n 1),
    card_rectParkingFunctions_of_pos (by omega) (Nat.sub_le n 1)]
  have h1 : n - (n - 1) + 1 = 2 := by omega
  have h2 : n - 1 - 1 = n - 2 := by omega
  rw [h1, h2]

/-- **Superdiagonal characterization (`m = n + 1, t = n - 1`)**: for `1 ≤ n`, a tuple
`α : Fin (n + 1) → Fin n` is an `(n - 1)`-metered `(n + 1, n)`-parking function if and only if its
first `n` entries form a classical parking function and its final entry satisfies
`α (Fin.last n) ≤ α 0`. -/
theorem isMeteredParkingFunction_succ_sub_one_iff {n : ℕ} (hn : 1 ≤ n)
    (α : Fin (n + 1) → Fin n) :
    IsMeteredParkingFunction (n - 1) α ↔
      IsParkingFunction (prefixCars α) ∧ α (Fin.last n) ≤ α ⟨0, by omega⟩ := by
  rw [isMeteredParkingFunction_add_sub_one_iff_parkingOutcomePerm (k := 1) hn α]
  have h0_eq : prefixCars α ⟨0, hn⟩ = α ⟨0, by omega⟩ := rfl
  constructor
  · rintro ⟨hpref, htail⟩
    have h0 := htail ⟨0, Nat.zero_lt_one⟩
    have hmod : (⟨(0 : ℕ) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (Nat.zero_mod n)
    have hlast : (⟨n + 0, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (Nat.add_zero n)
    rw [hmod, parkingOutcomePerm_zero (prefixCars α) hpref hn, h0_eq, hlast] at h0
    exact ⟨hpref, h0⟩
  · rintro ⟨hpref, hle⟩
    refine ⟨hpref, fun r ↦ ?_⟩
    have hr0 : r.1 = 0 := by omega
    have hmod : (⟨r.1 % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0, hn⟩ :=
      Fin.ext (by dsimp only; rw [hr0, Nat.zero_mod])
    have hlast : (⟨n + r.1, by omega⟩ : Fin (n + 1)) = Fin.last n :=
      Fin.ext (by dsimp; omega)
    rw [hmod, parkingOutcomePerm_zero (prefixCars α) hpref hn, h0_eq, hlast]
    exact hle

/-- **Superdiagonal first-entry sum identity (`m = n + 1, t = n - 1`)**: for `1 ≤ n`, the number of
`(n - 1)`-metered `(n + 1, n)`-parking functions equals the sum of the `1`-indexed first entries
`(α 0).1 + 1` over all classical parking functions `α ∈ parkingFunctions n`. -/
theorem mpfCount_succ_sub_one_eq_sum_first {n : ℕ} (hn : 1 ≤ n) :
    mpfCount (n + 1) n (n - 1) = ∑ α ∈ parkingFunctions n, ((α ⟨0, hn⟩).1 + 1) := by
  classical
  rw [mpfCount_add_sub_one_eq_sum_perm (n := n) (k := 1) hn]
  let outPerm : {x // x ∈ parkingFunctions n} → Equiv.Perm (Fin n) :=
    fun x ↦ parkingOutcomePerm x.1 (mem_parkingFunctions.mp x.2)
  have hterm : ∀ π : Equiv.Perm (Fin n),
      (∏ s : Fin n, spiroSpan π.symm s) * ∏ j : Fin 1, ((π ⟨j.1 % n, Nat.mod_lt _ hn⟩).1 + 1) =
        ∑ x ∈ (parkingFunctions n).attach with outPerm x = π, ((x.1 ⟨0, hn⟩).1 + 1) := by
    intro π
    have hprod1 : (∏ j : Fin 1, ((π ⟨j.1 % n, Nat.mod_lt _ hn⟩).1 + 1)) = (π ⟨0, hn⟩).1 + 1 := by
      rw [Fin.prod_univ_one]
      have h0 : (⟨(0 : Fin 1).1 % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0, hn⟩ :=
        Fin.ext (Nat.zero_mod n)
      rw [h0]
    rw [hprod1, ← card_parkingFunctions_outcome_eq π]
    have hconst : ∀ x ∈ (parkingFunctions n).attach.filter (fun x ↦ outPerm x = π),
        (x.1 ⟨0, hn⟩).1 + 1 = (π ⟨0, hn⟩).1 + 1 := by
      intro x hx
      have hπ : outPerm x = π := (Finset.mem_filter.mp hx).2
      have h0 := parkingOutcomePerm_zero x.1 (mem_parkingFunctions.mp x.2) hn
      rw [← hπ]
      dsimp [outPerm]
      rw [h0]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  simp_rw [hterm]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.sum_attach (parkingFunctions n) fun α ↦ (α ⟨0, hn⟩).1 + 1

/-! ### Statement-discrepancy counterexamples for the outcome-span enumeration -/

/-- Exact value `mpfCount 5 4 3 = 257` at `n = 4, k = 1`. -/
theorem mpfCount_five_four_three : mpfCount 5 4 3 = 257 := by
  rw [mpfCount_add_sub_one_eq_sum_perm (n := 4) (k := 1) (by decide)]
  decide

/-- Evaluating the uninverted outcome-span sum `∑ π, (∏ i, spiroSpan π i) * ((π 0).1 + 1)` on
`Fin 4` yields `256` rather than `257`. -/
theorem sum_perm_spiroSpan_uninverted_five_four_three :
    (∑ π : Equiv.Perm (Fin 4), (∏ i : Fin 4, spiroSpan π i) * ((π 0).1 + 1)) = 256 := by
  decide

/-- **Counterexample to omitting `.symm` in `spiroSpan` at `n = 4, k = 1`**: `mpfCount 5 4 3 = 257`
differs from the uninverted sum `∑ π : Equiv.Perm (Fin 4), (∏ i, spiroSpan π i) * ((π 0).1 + 1) =
256`. -/
theorem mpfCount_five_four_three_ne_uninverted_spiro_sum :
    mpfCount 5 4 3 ≠
      ∑ π : Equiv.Perm (Fin 4), (∏ i : Fin 4, spiroSpan π i) * ((π 0).1 + 1) := by
  rw [mpfCount_five_four_three, sum_perm_spiroSpan_uninverted_five_four_three]
  decide

/-- Exact value `mpfCount 6 4 3 = 540` at `n = 4, k = 2`. -/
theorem mpfCount_six_four_three : mpfCount 6 4 3 = 540 := by
  rw [mpfCount_add_sub_one_eq_sum_perm (n := 4) (k := 2) (by decide)]
  decide

/-- Evaluating the uninverted outcome-span sum at `n = 4, k = 2` yields `543` rather than `540`. -/
theorem sum_perm_spiroSpan_uninverted_six_four_three :
    (∑ π : Equiv.Perm (Fin 4),
      (∏ i : Fin 4, spiroSpan π i) *
        ∏ j : Fin 2, ((π ⟨j.1 % 4, Nat.mod_lt _ (by decide)⟩).1 + 1)) = 543 := by
  decide

/-- **Counterexample to omitting `.symm` in `spiroSpan` at `n = 4, k = 2`**: `mpfCount 6 4 3 = 540`
differs from the uninverted sum `543` (showing the uninverted sum can both undercount and
overcount). -/
theorem mpfCount_six_four_three_ne_uninverted_spiro_sum :
    mpfCount 6 4 3 ≠
      ∑ π : Equiv.Perm (Fin 4),
        (∏ i : Fin 4, spiroSpan π i) *
          ∏ j : Fin 2, ((π ⟨j.1 % 4, Nat.mod_lt _ (by decide)⟩).1 + 1) := by
  rw [mpfCount_six_four_three, sum_perm_spiroSpan_uninverted_six_four_three]
  decide

/-- **Window-endpoint discrepancy witness on `Fin 3`**: for the permutation `Equiv.swap 1 2`
(`![0, 2, 1]`, corresponding to `132` in `1`-indexed one-line notation) at final position `2`
(`1`-indexed `i = 3`), no `j ∈ {1, 2, 3}` satisfies `π r ≤ π 2` across the `(j + 1)`-index window
`3 - j ≤ r.1 + 1 ≤ 3`, because `r = 1` (`1`-indexed `N = 2`, where `π 1 = 2 > 1 = π 2`) belongs to
that window for every `j ∈ {1, 2, 3}`. -/
theorem no_valid_j_off_by_one_window_perm132 :
    ¬ ∃ j ∈ Finset.Icc 1 3,
      ∀ r : Fin 3, 3 - j ≤ r.1 + 1 → r.1 ≤ 2 →
        (Equiv.swap (1 : Fin 3) 2) r ≤ (Equiv.swap (1 : Fin 3) 2) 2 := by
  decide

end Papers.arxiv_2406_12941
