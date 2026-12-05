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

public import Papers.arxiv_2406_12941.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Displacement, Lucky Cars, and Extreme-Luck Enumerations

This module formalizes the lucky-car and displacement statistics, per-car displacement bounds,
`[n - t]^m` lower bounds, `(2, n)` enumeration, and exact extreme-luck enumerations (`lucky = 1`
and `lucky = m`) for `t`-metered `(m, n)`-parking functions, proved under standard Lean axioms.

## Main declarations

* `IsLuckyCar`, `luckyCount`, `carDisplacement`, `totalDisplacement`, `carDisplacement_le`,
  `add_le_of_meteredOutcome_eq_none`, `meteredOutcome_isSome_of_add_lt`.
* `sub_pow_le_mpfCount`, `int_sub_pow_le_mpfCount`, `mpfCount_two_two_four_lt_int_sub_pow`,
  `mpfCount_two_left`.
* `card_meteredParkingFunctions_luckyCount_eq_one`,
  `card_meteredParkingFunctions_luckyCount_eq_one_int`,
  `luckyCount_eq_one_counterexample_m4_n2_t1`,
  `card_meteredParkingFunctions_luckyCount_eq_self`,
  `card_meteredParkingFunctions_luckyCount_eq_self_div`.

## Source correspondence

* `main.tex` (`arXiv:2406.12941v1`):
  * Section 2 (`\label{prop:disp}`, unnumbered corollary).
  * Section 6.

## Formalization Notes

1. Unnumbered corollary following `\label{prop:disp}` (`mpf_{m,n}(t) ≥ (n - t)^m` for all
   `n, m, t ∈ ℕ`): over `ℤ`, when `t > n` and `m` is even, `(n - t)^m` can exceed `mpf_{m,n}(t)`
   (at `m = 2, n = 2, t = 4`, `mpf_{2,2}(4) = 3 < 4 = (2 - 4)^2`, recorded in
   `mpfCount_two_two_four_lt_int_sub_pow`). The inequality holds unconditionally in `ℕ` with
   truncated subtraction (`sub_pow_le_mpfCount`) and over `ℤ` for `t ≤ n`
   (`int_sub_pow_le_mpfCount`).
2. `\label{prop:tlucky}` (`m, n ≥ 2`, `t ≤ m - 1`): requires the standing positive-meter assumption
   `1 ≤ t` from `\label{def: metered}`; equation `\label{eq:oneluckycar}` requires `m ≤ n + 1` over
   `ℤ` so `n - m + 1 ≥ 0` (at `m = 4, n = 2, t = 1`, the count is `0 ≠ -1`, recorded in
   `luckyCount_eq_one_counterexample_m4_n2_t1`), while `n + 1 - m` in `ℕ` holds unconditionally
   (`card_meteredParkingFunctions_luckyCount_eq_one`); and equation `\label{eq:mluckycars}` requires
   `t ≤ n` when writing `n.descFactorial t` as `n! / (n - t)!`
   (`card_meteredParkingFunctions_luckyCount_eq_self` and
   `card_meteredParkingFunctions_luckyCount_eq_self_div`).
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


/-! ### Lucky cars, displacement bounds, `(n - t) ^ m` lower bound, and `(2, n)` count -/

/-- Car `i : Fin m` is *lucky* under the `t`-metered parking scheme for `α : Fin m → Fin n` if it
parks directly in its preferred spot `α i`. -/
def IsLuckyCar (t : ℕ) {m n : ℕ} (α : Fin m → Fin n) (i : Fin m) : Prop :=
  meteredOutcome t α i = some (α i)

theorem isLuckyCar_def (t : ℕ) {m n : ℕ} (α : Fin m → Fin n) (i : Fin m) :
    IsLuckyCar t α i = (meteredOutcome t α i = some (α i)) :=
  rfl

theorem isLuckyCar_iff {t m n : ℕ} {α : Fin m → Fin n} {i : Fin m} :
    IsLuckyCar t α i ↔ meteredOutcome t α i = some (α i) :=
  Iff.rfl

/-- Car `i` is lucky if and only if its preferred spot `α i` is unoccupied when car `i` arrives. -/
theorem isLuckyCar_iff_notMem {t m n : ℕ} {α : Fin m → Fin n} {i : Fin m} :
    IsLuckyCar t α i ↔ α i ∉ meteredOccupiedBefore t α i := by
  rw [isLuckyCar_iff, meteredOutcome_eq_some_iff]
  exact ⟨fun h ↦ h.2.1, fun h ↦
    ⟨le_rfl, h, fun _ hge hlt ↦ absurd (lt_of_le_of_lt hge hlt) (lt_irrefl _)⟩⟩

/-- Decidability instance for `IsLuckyCar`. -/
instance instDecidableIsLuckyCar (t : ℕ) {m n : ℕ} (α : Fin m → Fin n) (i : Fin m) :
    Decidable (IsLuckyCar t α i) :=
  decidable_of_iff (meteredOutcome t α i = some (α i)) isLuckyCar_iff.symm

/-- Car `0` is always lucky under any meter `t`. -/
@[simp]
theorem isLuckyCar_zero (t : ℕ) {m n : ℕ} (α : Fin m → Fin n) (hm : 0 < m) :
    IsLuckyCar t α ⟨0, hm⟩ := by
  rw [isLuckyCar_iff, meteredOutcome_zero]

/-- Number `lucky(α)` of lucky cars in `α : Fin m → Fin n` under a `t`-step meter. -/
def luckyCount (t : ℕ) {m n : ℕ} (α : Fin m → Fin n) : ℕ :=
  (Finset.univ.filter (IsLuckyCar t α)).card

theorem luckyCount_def (t : ℕ) {m n : ℕ} (α : Fin m → Fin n) :
    luckyCount t α = (Finset.univ.filter (IsLuckyCar t α)).card :=
  rfl

/-- Displacement `d_i(α)` of car `i : Fin m` under a `t`-step meter: `p.1 - (α i).1` when car `i`
parks in spot `p`, and `0` when car `i` fails to park. -/
def carDisplacement (t : ℕ) {m n : ℕ} (α : Fin m → Fin n) (i : Fin m) : ℕ :=
  match meteredOutcome t α i with
  | some p => p.1 - (α i).1
  | none => 0

theorem carDisplacement_def (t : ℕ) {m n : ℕ} (α : Fin m → Fin n) (i : Fin m) :
    carDisplacement t α i =
      match meteredOutcome t α i with
      | some p => p.1 - (α i).1
      | none => 0 :=
  rfl

@[simp]
theorem carDisplacement_of_eq_some {t m n : ℕ} {α : Fin m → Fin n} {i : Fin m} {p : Fin n}
    (h : meteredOutcome t α i = some p) :
    carDisplacement t α i = p.1 - (α i).1 := by
  rw [carDisplacement_def, h]

@[simp]
theorem carDisplacement_of_eq_none {t m n : ℕ} {α : Fin m → Fin n} {i : Fin m}
    (h : meteredOutcome t α i = none) :
    carDisplacement t α i = 0 := by
  rw [carDisplacement_def, h]

/-- Total displacement `d(α) = ∑ i, d_i(α)` of `α : Fin m → Fin n` under a `t`-step meter. -/
def totalDisplacement (t : ℕ) {m n : ℕ} (α : Fin m → Fin n) : ℕ :=
  ∑ i : Fin m, carDisplacement t α i

theorem totalDisplacement_def (t : ℕ) {m n : ℕ} (α : Fin m → Fin n) :
    totalDisplacement t α = ∑ i : Fin m, carDisplacement t α i :=
  rfl

/-- If car `i` parks in spot `p` under a `t`-step meter, then `p.1 ≤ (α i).1 + t`. -/
theorem val_le_add_of_meteredOutcome_eq_some {t m n : ℕ} {α : Fin m → Fin n} {i : Fin m}
    {p : Fin n} (h : meteredOutcome t α i = some p) :
    p.1 ≤ (α i).1 + t := by
  obtain ⟨hle, _, hprev⟩ := meteredOutcome_eq_some_iff.mp h
  let S := Finset.univ.filter fun s : Fin n ↦ (α i).1 ≤ s.1 ∧ s.1 < p.1
  have hSsub : S ⊆ meteredOccupiedBefore t α i := fun s hs ↦
    hprev s (Finset.mem_filter.mp hs).2.1 (Finset.mem_filter.mp hs).2.2
  have hcard : p.1 - (α i).1 ≤ t := by
    rw [← card_fin_filter_Ico (α i).1 (le_of_lt p.2)]
    exact (Finset.card_le_card hSsub).trans (card_meteredOccupiedBefore_le t α i)
  have hval : (α i).1 ≤ p.1 := hle
  omega

/-- **Metered displacement bound**: `carDisplacement t α i ≤ t` for all `t`, `α`, and `i`. -/
theorem carDisplacement_le (t : ℕ) {m n : ℕ} (α : Fin m → Fin n) (i : Fin m) :
    carDisplacement t α i ≤ t := by
  cases h : meteredOutcome t α i with
  | none =>
    rw [carDisplacement_of_eq_none h]; exact Nat.zero_le t
  | some p =>
    rw [carDisplacement_of_eq_some h]
    have hle := val_le_add_of_meteredOutcome_eq_some h
    omega

/-- **Failure threshold for metered parking**: if `meteredOutcome t α i = none`, then
`n ≤ (α i).1 + t` (equivalently `a_i ≥ n - t + 1` in `1`-indexed coordinates). -/
theorem add_le_of_meteredOutcome_eq_none {t m n : ℕ} {α : Fin m → Fin n} {i : Fin m}
    (h : meteredOutcome t α i = none) :
    n ≤ (α i).1 + t := by
  have hall := meteredOutcome_eq_none_iff.mp h
  let S := Finset.univ.filter fun s : Fin n ↦ (α i).1 ≤ s.1 ∧ s.1 < n
  have hSsub : S ⊆ meteredOccupiedBefore t α i := fun s hs ↦
    hall s (Finset.mem_filter.mp hs).2.1
  have hcard : n - (α i).1 ≤ t := by
    rw [← card_fin_filter_Ico (α i).1 le_rfl]
    exact (Finset.card_le_card hSsub).trans (card_meteredOccupiedBefore_le t α i)
  have hlt : (α i).1 < n := (α i).2
  omega

/-- Any car whose preferred spot satisfies `(α i).1 + t < n` is guaranteed to park under a `t`-step
meter. -/
theorem meteredOutcome_isSome_of_add_lt {t m n : ℕ} {α : Fin m → Fin n} {i : Fin m}
    (h : (α i).1 + t < n) :
    (meteredOutcome t α i).isSome := by
  cases ho : meteredOutcome t α i with
  | some _ => rfl
  | none => exact absurd (add_le_of_meteredOutcome_eq_none ho) (not_le_of_gt h)

/-- Every preference tuple whose entries all satisfy `(α i).1 + t < n` is a `t`-metered
`(m, n)`-parking function. -/
theorem isMeteredParkingFunction_of_forall_add_lt {t m n : ℕ} {α : Fin m → Fin n}
    (h : ∀ i : Fin m, (α i).1 + t < n) :
    IsMeteredParkingFunction t α :=
  fun i ↦ meteredOutcome_isSome_of_add_lt (h i)

/-- **Natural-number lower bound `(n - t) ^ m ≤ mpfCount m n t`**: holds unconditionally for all
`m, n, t : ℕ` by embedding `Fin m → Fin (n - t)` into `meteredParkingFunctions m n t`. -/
theorem sub_pow_le_mpfCount (m n t : ℕ) : (n - t) ^ m ≤ mpfCount m n t := by
  rw [mpfCount_def]
  have hdom : (n - t) ^ m = (Finset.univ : Finset (Fin m → Fin (n - t))).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [hdom]
  refine Finset.card_le_card_of_injOn
    (fun β : Fin m → Fin (n - t) ↦ fun i ↦ Fin.castLE (Nat.sub_le n t) (β i))
    (fun β _ ↦ Finset.mem_coe.mpr (mem_meteredParkingFunctions.mpr
      (isMeteredParkingFunction_of_forall_add_lt fun i ↦ by
        have hβ := (β i).2; simp only [Fin.val_castLE]; omega)))
    (fun _ _ _ _ heq ↦ funext fun i ↦ Fin.castLE_injective (Nat.sub_le n t) (congrFun heq i))

/-- **Integer lower bound `((n : ℤ) - t) ^ m ≤ mpfCount m n t` for `t ≤ n`**. -/
theorem int_sub_pow_le_mpfCount {m n t : ℕ} (htn : t ≤ n) :
    ((n : ℤ) - t) ^ m ≤ (mpfCount m n t : ℤ) := by
  have hcast : ((n : ℤ) - t) = ((n - t : ℕ) : ℤ) := (Int.ofNat_sub htn).symm
  rw [hcast, ← Nat.cast_pow]
  exact Nat.cast_le.mpr (sub_pow_le_mpfCount m n t)

/-- **Counterexample to the unguarded integer bound `((n : ℤ) - t) ^ m ≤ mpfCount m n t` when
`t > n`**: at `m = 2, n = 2, t = 4`, `mpfCount 2 2 4 = 3 < 4 = (2 - 4) ^ 2`. -/
theorem mpfCount_two_two_four_lt_int_sub_pow :
    (mpfCount 2 2 4 : ℤ) < ((2 : ℤ) - 4) ^ 2 := by
  have hcnt : mpfCount 2 2 4 = 3 := by decide
  rw [hcnt]; norm_num

/-- Structural characterization of `meteredParkingFunctions 2 n t` for `1 ≤ n` and `1 ≤ t`: every
pair in `Fin 2 → Fin n` succeeds except the constant last-spot tuple `(n - 1, n - 1)`. -/
theorem meteredParkingFunctions_two_left {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) :
    meteredParkingFunctions 2 n t =
      Finset.univ.erase (fun _ : Fin 2 ↦ ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) := by
  let lastSpot : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  have h0_out : ∀ α : Fin 2 → Fin n, meteredOutcome t α 0 = some (α 0) :=
    fun α ↦ meteredOutcome_zero t α (by decide)
  have hocc₁ : ∀ α : Fin 2 → Fin n, meteredOccupiedBefore t α 1 = {α 0} := fun α ↦ by
    ext p
    simp only [mem_meteredOccupiedBefore, Finset.mem_singleton]
    constructor
    · rintro ⟨k, hk, _, hkp⟩
      have hk0 : k = 0 := Fin.ext (by omega)
      rw [hk0, h0_out α] at hkp
      exact (Option.some.inj hkp).symm
    · rintro rfl
      exact ⟨0, by decide, by omega, h0_out α⟩
  ext α
  simp only [mem_meteredParkingFunctions, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · intro hα heq
    have hnone : meteredOutcome t α 1 = none := by
      rw [meteredOutcome_eq_none_iff, hocc₁]
      intro s hs
      rw [heq] at hs ⊢
      have hs_val : n - 1 ≤ s.1 := hs
      have hs_eq : s = lastSpot := Fin.ext (by have := s.2; dsimp [lastSpot]; omega)
      exact Finset.mem_singleton.mpr hs_eq
    have his := hα 1
    rw [hnone] at his; cases his
  · intro hne i
    fin_cases i
    · dsimp; rw [h0_out α]; rfl
    · dsimp
      rw [meteredOutcome_isSome_iff, hocc₁]
      by_cases h1 : α 1 < lastSpot
      · by_cases h0 : lastSpot = α 0
        · exact ⟨α 1, le_rfl, fun hm ↦ ne_of_lt h1 ((Finset.mem_singleton.mp hm).trans h0.symm)⟩
        · exact ⟨lastSpot, le_of_lt h1, fun hm ↦ h0 (Finset.mem_singleton.mp hm)⟩
      · have h1_ge : n - 1 ≤ (α 1).1 := le_of_not_gt h1
        have h1_eq : α 1 = lastSpot := Fin.ext (by have := (α 1).2; dsimp [lastSpot]; omega)
        have h0_ne : α 0 ≠ lastSpot := fun h0_eq ↦ hne (funext fun r ↦ by
          fin_cases r
          · exact h0_eq
          · exact h1_eq)
        exact ⟨lastSpot, h1_eq.le, fun hm ↦ h0_ne (Finset.mem_singleton.mp hm).symm⟩

/-- **Exact `(2, n)` metered count**: for `1 ≤ n` and `1 ≤ t`, `mpfCount 2 n t = n ^ 2 - 1`. -/
theorem mpfCount_two_left {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) :
    mpfCount 2 n t = n ^ 2 - 1 := by
  rw [mpfCount_def, meteredParkingFunctions_two_left hn ht,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

/-! ### Exact enumerations for `1` lucky car and `m` lucky cars -/

private lemma luckyCount_eq_one_iff {t m n : ℕ} (hm : 0 < m) {α : Fin m → Fin n} :
    luckyCount t α = 1 ↔ ∀ i : Fin m, 0 < i.1 → ¬ IsLuckyCar t α i := by
  rw [luckyCount_def]
  have h0 : (⟨0, hm⟩ : Fin m) ∈ Finset.univ.filter (IsLuckyCar t α) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, isLuckyCar_zero t α hm⟩
  constructor
  · intro hcard i hi hli
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard
    have hc0 : ⟨0, hm⟩ = c := Finset.mem_singleton.mp (hc ▸ h0)
    have hci : i = c := Finset.mem_singleton.mp
      (hc ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hli⟩)
    exact absurd (congrArg Fin.val (hci.trans hc0.symm)) (ne_of_gt hi)
  · intro hunl
    have heq : Finset.univ.filter (IsLuckyCar t α) = {⟨0, hm⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hli ↦ by
        by_contra hne
        exact hunl i (Nat.pos_of_ne_zero fun hz ↦ hne (Fin.ext hz)) hli,
        fun h ↦ h ▸ isLuckyCar_zero t α hm⟩
    rw [heq, Finset.card_singleton]

private lemma mem_occupied_iff_Ico_of_prefix_shift {t m n : ℕ} {α : Fin m → Fin n} (hm : 0 < m)
    {i : Fin m}
    (hprev : ∀ k : Fin m, k.1 < i.1 →
      ∃ hkn : (α ⟨0, hm⟩).1 + k.1 < n, meteredOutcome t α k = some ⟨(α ⟨0, hm⟩).1 + k.1, hkn⟩)
    {s : Fin n} :
    s ∈ meteredOccupiedBefore t α i ↔
      (α ⟨0, hm⟩).1 + (i.1 - t) ≤ s.1 ∧ s.1 < (α ⟨0, hm⟩).1 + i.1 := by
  rw [mem_meteredOccupiedBefore]
  constructor
  · rintro ⟨k, hki, hwin, hks⟩
    obtain ⟨_, hkeq⟩ := hprev k hki
    rw [hkeq] at hks
    have hsval : (α ⟨0, hm⟩).1 + k.1 = s.1 := congrArg Fin.val (Option.some.inj hks)
    omega
  · rintro ⟨hlo, hhi⟩
    let kval := s.1 - (α ⟨0, hm⟩).1
    have hk_lt_i : kval < i.1 := by omega
    let k : Fin m := ⟨kval, lt_trans hk_lt_i i.2⟩
    obtain ⟨hkn, hkeq⟩ := hprev k hk_lt_i
    refine ⟨k, hk_lt_i, by dsimp [k, kval]; omega, ?_⟩
    rw [hkeq]
    exact congrArg some (Fin.ext (by dsimp [k, kval]; omega))

private lemma single_lucky_characterization {t m n : ℕ} (hm : 0 < m) {α : Fin m → Fin n} :
    (IsMeteredParkingFunction t α ∧ luckyCount t α = 1) ↔
      (α ⟨0, hm⟩).1 + (m - 1) < n ∧
        ∀ i : Fin m, 0 < i.1 →
          (α ⟨0, hm⟩).1 + (i.1 - t) ≤ (α i).1 ∧ (α i).1 < (α ⟨0, hm⟩).1 + i.1 := by
  rw [luckyCount_eq_one_iff hm]
  constructor
  · rintro ⟨hα, hunl⟩
    have hshift : ∀ i : Fin m,
        ∃ hin : (α ⟨0, hm⟩).1 + i.1 < n,
          meteredOutcome t α i = some ⟨(α ⟨0, hm⟩).1 + i.1, hin⟩ ∧
          (0 < i.1 → (α ⟨0, hm⟩).1 + (i.1 - t) ≤ (α i).1 ∧ (α i).1 < (α ⟨0, hm⟩).1 + i.1) := by
      intro i
      induction hd : i.1 using Nat.strong_induction_on generalizing i with
      | _ d ih =>
        subst hd
        rcases Nat.eq_zero_or_pos i.1 with hz | hpos
        · have hi0 : i = ⟨0, hm⟩ := Fin.ext hz
          subst hi0
          refine ⟨by simp, ?_, fun h ↦ absurd h (lt_irrefl 0)⟩
          simp
        · have hprev : ∀ k : Fin m, k.1 < i.1 →
              ∃ hkn : (α ⟨0, hm⟩).1 + k.1 < n,
                meteredOutcome t α k = some ⟨(α ⟨0, hm⟩).1 + k.1, hkn⟩ :=
            fun k hki ↦ let ⟨hkn, hko, _⟩ := ih k.1 hki k rfl; ⟨hkn, hko⟩
          have hmem_αi : α i ∈ meteredOccupiedBefore t α i := by
            by_contra hnot; exact hunl i hpos (isLuckyCar_iff_notMem.mpr hnot)
          obtain ⟨hlo_i, hhi_i⟩ := (mem_occupied_iff_Ico_of_prefix_shift hm hprev).mp hmem_αi
          let p := meteredOutcomeSpot t α hα i
          have hp_out : meteredOutcome t α i = some p :=
            meteredOutcome_eq_some_meteredOutcomeSpot t α hα i
          obtain ⟨hαp, hp_not, hp_prev⟩ := meteredOutcome_eq_some_iff.mp hp_out
          have hαp_val : (α i).1 ≤ p.1 := hαp
          have hp_ge : (α ⟨0, hm⟩).1 + i.1 ≤ p.1 := by
            by_contra hlt
            exact hp_not ((mem_occupied_iff_Ico_of_prefix_shift hm hprev).mpr
              ⟨le_trans hlo_i hαp_val, lt_of_not_ge hlt⟩)
          have hin : (α ⟨0, hm⟩).1 + i.1 < n := lt_of_le_of_lt hp_ge p.2
          let q : Fin n := ⟨(α ⟨0, hm⟩).1 + i.1, hin⟩
          have hp_le : p.1 ≤ q.1 := by
            by_contra hgt
            have hq_mem := hp_prev q hhi_i.le (lt_of_not_ge hgt)
            exact lt_irrefl _ ((mem_occupied_iff_Ico_of_prefix_shift hm hprev).mp hq_mem).2
          have hpq : p = q := Fin.ext (le_antisymm hp_le hp_ge)
          rw [hpq] at hp_out
          exact ⟨hin, hp_out, fun _ ↦ ⟨hlo_i, hhi_i⟩⟩
    obtain ⟨hlast, _, _⟩ := hshift ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
    exact ⟨hlast, fun i hi ↦ (hshift i).2.2 hi⟩
  · rintro ⟨hbound, hwin⟩
    have hshift : ∀ i : Fin m,
        ∃ hin : (α ⟨0, hm⟩).1 + i.1 < n,
          meteredOutcome t α i = some ⟨(α ⟨0, hm⟩).1 + i.1, hin⟩ := by
      intro i
      induction hd : i.1 using Nat.strong_induction_on generalizing i with
      | _ d ih =>
        subst hd
        rcases Nat.eq_zero_or_pos i.1 with hz | hpos
        · have hi0 : i = ⟨0, hm⟩ := Fin.ext hz
          subst hi0
          exact ⟨by simp, by simp⟩
        · have hin : (α ⟨0, hm⟩).1 + i.1 < n := by have := i.2; omega
          let q : Fin n := ⟨(α ⟨0, hm⟩).1 + i.1, hin⟩
          have hprev : ∀ k : Fin m, k.1 < i.1 →
              ∃ hkn : (α ⟨0, hm⟩).1 + k.1 < n,
                meteredOutcome t α k = some ⟨(α ⟨0, hm⟩).1 + k.1, hkn⟩ :=
            fun k hki ↦ ih k.1 hki k rfl
          obtain ⟨hlo_i, hhi_i⟩ := hwin i hpos
          refine ⟨hin, meteredOutcome_eq_some_iff.mpr ⟨hhi_i.le, ?_, fun s has hsq ↦ ?_⟩⟩
          · intro hq_mem
            exact lt_irrefl _ ((mem_occupied_iff_Ico_of_prefix_shift hm hprev).mp hq_mem).2
          · exact (mem_occupied_iff_Ico_of_prefix_shift hm hprev).mpr ⟨le_trans hlo_i has, hsq⟩
    refine ⟨fun i ↦ ?_, fun i hpos hli ↦ ?_⟩
    · obtain ⟨_, ho⟩ := hshift i; rw [ho]; rfl
    · obtain ⟨_, ho⟩ := hshift i
      rw [isLuckyCar_iff, ho] at hli
      have heq : (α ⟨0, hm⟩).1 + i.1 = (α i).1 := congrArg Fin.val (Option.some.inj hli)
      have hlt := (hwin i hpos).2
      omega

private lemma prod_range_add_one_eq_fact (k : ℕ) :
    (∏ r ∈ Finset.range k, (r + 1)) = k.factorial := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]

private lemma prod_min_add_one (t d : ℕ) (ht1 : 1 ≤ t) :
    (∏ r : Fin (t - 1 + d), min (r.1 + 1) t) = (t - 1).factorial * t ^ d := by
  induction d with
  | zero =>
    simp only [Nat.add_zero, pow_zero, mul_one]
    have hmin : ∀ r : Fin (t - 1), min (r.1 + 1) t = r.1 + 1 := fun r ↦
      Nat.min_eq_left (by have := r.2; omega)
    calc
      (∏ r : Fin (t - 1), min (r.1 + 1) t)
          = ∏ r : Fin (t - 1), (r.1 + 1) := Finset.prod_congr rfl fun r _ ↦ hmin r
      _ = ∏ r ∈ Finset.range (t - 1), (r + 1) := Fin.prod_univ_eq_prod_range (· + 1) (t - 1)
      _ = (t - 1).factorial := prod_range_add_one_eq_fact (t - 1)
  | succ d ih =>
    rw [Nat.add_succ, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.min_eq_right (by omega), pow_succ, mul_assoc]

/-- **Exact count of `t`-metered `(m, n)`-parking functions with `1` lucky car**: for `1 ≤ t` and
`t ≤ m - 1` (which implies `2 ≤ m`), the number of `α ∈ MPF_{m,n}(t)` with `luckyCount t α = 1` is
`(t - 1)! * (n + 1 - m) * t ^ (m - t)` (valid for all `n : ℕ`, evaluating to `0` when `n < m`). -/
theorem card_meteredParkingFunctions_luckyCount_eq_one {m n t : ℕ} (ht1 : 1 ≤ t)
    (htm : t ≤ m - 1) :
    ((meteredParkingFunctions m n t).filter fun α ↦ luckyCount t α = 1).card =
      (t - 1).factorial * (n + 1 - m) * t ^ (m - t) := by
  have hm2 : 2 ≤ m := by omega
  have hm0 : 0 < m := by omega
  let Box := Fin (n + 1 - m) × ((r : Fin (m - 1)) → Fin (min (r.1 + 1) t))
  have hbij :
      ((meteredParkingFunctions m n t).filter fun α ↦ luckyCount t α = 1).card =
        (Finset.univ : Finset Box).card := by
    refine (Finset.card_bij
      (fun (p : Box) _ ↦ fun i : Fin m ↦
        if hi : i.1 = 0 then
          ⟨p.1.1, by have := p.1.2; omega⟩
        else
          let r : Fin (m - 1) := ⟨i.1 - 1, by have := i.2; omega⟩
          ⟨p.1.1 + (i.1 - t) + (p.2 r).1, by
            have hp1 := p.1.2
            have hp2 := (p.2 r).2
            have hi_lt := i.2
            dsimp [r] at hp2
            omega⟩)
      (fun p _ ↦ ?_)
      (fun p₁ _ p₂ _ heq ↦ ?_)
      (fun α hα ↦ ?_)).symm
    · rw [Finset.mem_filter, mem_meteredParkingFunctions, single_lucky_characterization hm0]
      refine ⟨by have hp1 := p.1.2; change p.1.1 + (m - 1) < n; omega, fun i hi ↦ ?_⟩
      have hne : i.1 ≠ 0 := ne_of_gt hi
      simp only [hne, ↓reduceDIte]
      have hp2 := (p.2 ⟨i.1 - 1, by have := i.2; omega⟩).2
      dsimp only at hp2 ⊢
      omega
    · have h0 := congrArg Fin.val (congrFun heq ⟨0, hm0⟩)
      simp only [↓reduceDIte] at h0
      refine Prod.ext (Fin.ext h0) (funext fun r ↦ ?_)
      let i : Fin m := ⟨r.1 + 1, by have := r.2; omega⟩
      have hi := congrArg Fin.val (congrFun heq i)
      have hne : i.1 ≠ 0 := Nat.succ_ne_zero r.1
      simp only [hne, ↓reduceDIte] at hi
      have hsub : (⟨i.1 - 1, by have := i.2; omega⟩ : Fin (m - 1)) = r := Fin.ext rfl
      have hv1 : (p₁.2 ⟨i.1 - 1, by have := i.2; omega⟩).1 = (p₁.2 r).1 :=
        congrArg (fun x ↦ (p₁.2 x).1) hsub
      have hv2 : (p₂.2 ⟨i.1 - 1, by have := i.2; omega⟩).1 = (p₂.2 r).1 :=
        congrArg (fun x ↦ (p₂.2 x).1) hsub
      rw [hv1, hv2, h0] at hi
      exact Fin.ext (by omega)
    · rw [Finset.mem_filter, mem_meteredParkingFunctions,
        single_lucky_characterization hm0] at hα
      obtain ⟨hbound, hwin⟩ := hα
      let a₀ : Fin (n + 1 - m) := ⟨(α ⟨0, hm0⟩).1, by omega⟩
      let g : (r : Fin (m - 1)) → Fin (min (r.1 + 1) t) := fun r ↦
        let i : Fin m := ⟨r.1 + 1, by have := r.2; omega⟩
        ⟨(α i).1 - ((α ⟨0, hm0⟩).1 + (i.1 - t)), by
          obtain ⟨hlo, hhi⟩ := hwin i (Nat.succ_pos r.1)
          dsimp [i] at hlo hhi ⊢; omega⟩
      refine ⟨(a₀, g), Finset.mem_univ _, funext fun i ↦ ?_⟩
      by_cases hi : i.1 = 0
      · simp only [hi, ↓reduceDIte]
        have hi0 : i = ⟨0, hm0⟩ := Fin.ext hi
        subst hi0; rfl
      · simp only [hi, ↓reduceDIte]
        obtain ⟨hlo, _⟩ := hwin i (Nat.pos_of_ne_zero hi)
        apply Fin.ext
        dsimp [a₀, g]
        have hidx : (⟨i.1 - 1 + 1, by have := i.2; omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
        have hval : (α ⟨i.1 - 1 + 1, by have := i.2; omega⟩).1 = (α i).1 :=
          congrArg (fun x ↦ (α x).1) hidx
        rw [hval]; omega
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi]
  simp only [Fintype.card_fin]
  have hm_split : m - 1 = t - 1 + (m - t) := by omega
  rw [hm_split, prod_min_add_one t (m - t) ht1]
  ring

/-- **Integer formula for `t`-metered `(m, n)`-parking functions with `1` lucky car** under
`1 ≤ t`, `t ≤ m - 1`, and `m ≤ n + 1`. -/
theorem card_meteredParkingFunctions_luckyCount_eq_one_int {m n t : ℕ} (ht1 : 1 ≤ t)
    (htm : t ≤ m - 1) (hmn : m ≤ n + 1) :
    (((meteredParkingFunctions m n t).filter fun α ↦ luckyCount t α = 1).card : ℤ) =
      ((t - 1).factorial : ℤ) * ((n : ℤ) - m + 1) * (t : ℤ) ^ (m - t) := by
  rw [card_meteredParkingFunctions_luckyCount_eq_one ht1 htm]
  push_cast
  have hsub : ((n + 1 - m : ℕ) : ℤ) = (n : ℤ) - m + 1 := by omega
  rw [hsub]

/-- **Counterexample to the unguarded integer formula `(t - 1)! * (n - m + 1) * t ^ (m - t)` when
`m > n + 1`**: at `m = 4, n = 2, t = 1` (`2 ≤ m`, `2 ≤ n`, `1 ≤ t ≤ m - 1`), the cardinality is
`0`, whereas `(1 - 1)! * (2 - 4 + 1) * 1 ^ (4 - 1) = -1`. -/
theorem luckyCount_eq_one_counterexample_m4_n2_t1 :
    (((meteredParkingFunctions 4 2 1).filter fun α ↦ luckyCount 1 α = 1).card : ℤ) ≠
      ((1 - 1).factorial : ℤ) * ((2 : ℤ) - 4 + 1) * (1 : ℤ) ^ (4 - 1) := by
  rw [card_meteredParkingFunctions_luckyCount_eq_one (by decide) (by decide)]
  norm_num

private def allLuckyTuples (m n t : ℕ) : Finset (Fin m → Fin n) :=
  Finset.univ.filter fun α : Fin m → Fin n ↦ ∀ k i : Fin m, k.1 < i.1 → i.1 ≤ k.1 + t → α k ≠ α i

private lemma filter_luckyCount_eq_self_eq_allLuckyTuples (m n t : ℕ) :
    ((meteredParkingFunctions m n t).filter fun α ↦ luckyCount t α = m) =
      allLuckyTuples m n t := by
  ext α
  simp only [Finset.mem_filter, mem_meteredParkingFunctions, allLuckyTuples, Finset.mem_univ,
    true_and]
  have hall_iff : luckyCount t α = m ↔ ∀ i : Fin m, IsLuckyCar t α i := by
    rw [luckyCount_def]
    refine ⟨fun hcard i ↦ ?_, fun hall ↦ ?_⟩
    · have huniv : Finset.univ.filter (IsLuckyCar t α) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hcard)
      exact (Finset.mem_filter.mp (huniv ▸ Finset.mem_univ i)).2
    · have huniv : Finset.univ.filter (IsLuckyCar t α) = Finset.univ := by
        ext i; simp [hall i]
      rw [huniv, Finset.card_univ, Fintype.card_fin]
  rw [hall_iff]
  constructor
  · rintro ⟨_, hall⟩ k i hki hwin heq
    have hk := isLuckyCar_iff.mp (hall k)
    have hi := isLuckyCar_iff.mp (hall i)
    rw [heq] at hk
    exact meteredOccupiedBefore_injective_window hki hwin hk hi
  · intro hsep
    have hall : ∀ i : Fin m, IsLuckyCar t α i := by
      intro i
      induction hd : i.1 using Nat.strong_induction_on generalizing i with
      | _ d ih =>
        subst hd
        rw [isLuckyCar_iff_notMem]
        intro hmem
        obtain ⟨k, hki, hwin, hko⟩ := mem_meteredOccupiedBefore.mp hmem
        have hkl : meteredOutcome t α k = some (α k) := isLuckyCar_iff.mp (ih k.1 hki k rfl)
        rw [hkl] at hko
        exact hsep k i hki hwin (Option.some.inj hko)
    exact ⟨fun i ↦ by rw [isLuckyCar_iff.mp (hall i)]; rfl, hall⟩

private lemma card_allLuckyTuples_succ (m n t : ℕ) :
    (allLuckyTuples (m + 1) n t).card = (allLuckyTuples m n t).card * (n - min m t) := by
  have hmaps : ∀ α ∈ allLuckyTuples (m + 1) n t, α ∘ Fin.castSucc ∈ allLuckyTuples m n t := by
    intro α hα
    simp only [allLuckyTuples, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply] at hα ⊢
    exact fun k i hki hwin ↦ hα k.castSucc i.castSucc hki hwin
  have hfiber : ∀ β ∈ allLuckyTuples m n t,
      ((allLuckyTuples (m + 1) n t).filter fun α ↦ α ∘ Fin.castSucc = β).card = n - min m t := by
    intro β hβ
    let W := Finset.univ.filter fun k : Fin m ↦ m ≤ k.1 + t
    have hWcard : W.card = min m t := by
      have hf : W = Finset.univ.filter fun k : Fin m ↦ m - t ≤ k.1 ∧ k.1 < m := by
        ext k; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, k.2, and_true]; omega
      rw [hf, card_fin_filter_Ico (m - t) le_rfl]; omega
    have hβinj : Set.InjOn β W := by
      intro k₁ hk₁ k₂ hk₂ heq
      have hsep := (Finset.mem_filter.mp hβ).2
      have h₁ : m ≤ k₁.1 + t := (Finset.mem_filter.mp (Finset.mem_coe.mp hk₁)).2
      have h₂ : m ≤ k₂.1 + t := (Finset.mem_filter.mp (Finset.mem_coe.mp hk₂)).2
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exact False.elim (hsep k₁ k₂ hlt (by have := k₂.2; omega) heq)
      · rfl
      · exact False.elim (hsep k₂ k₁ hgt (by have := k₁.2; omega) heq.symm)
    have himg_card : (W.image β).card = min m t := by
      rw [Finset.card_image_of_injOn hβinj, hWcard]
    have hbij :
        ((allLuckyTuples (m + 1) n t).filter fun α ↦ α ∘ Fin.castSucc = β).card =
          (Finset.univ \ W.image β).card := by
      refine Finset.card_bij (fun α _ ↦ α (Fin.last m)) (fun α hα ↦ ?_)
        (fun α₁ hα₁ α₂ hα₂ hlast ↦ ?_) (fun s hs ↦ ?_)
      · obtain ⟨hαL, hαβ⟩ := Finset.mem_filter.mp hα
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun himg ↦ ?_⟩
        obtain ⟨k, hkW, hkβ⟩ := Finset.mem_image.mp himg
        exact (Finset.mem_filter.mp hαL).2 k.castSucc (Fin.last m) k.2
          (Finset.mem_filter.mp hkW).2 ((congrFun hαβ k).trans hkβ)
      · funext i
        refine Fin.lastCases hlast (fun r ↦ ?_) i
        exact (congrFun (Finset.mem_filter.mp hα₁).2 r).trans
          (congrFun (Finset.mem_filter.mp hα₂).2 r).symm
      · refine ⟨Fin.snoc β s, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          funext fun r ↦ by simp [Fin.snoc_castSucc]⟩, by simp [Fin.snoc_last]⟩
        intro k i hki hwin
        refine Fin.lastCases (fun hki' ↦ absurd hki' (Nat.not_lt_of_ge (Fin.le_last i)))
          (fun k' hki' ↦ ?_) k hki hwin
        refine Fin.lastCases ?_ (fun i' hki'' hwin' ↦ ?_) i hki'
        · intro _ hwin' heq
          rw [Fin.snoc_castSucc, Fin.snoc_last] at heq
          exact (Finset.mem_sdiff.mp hs).2
            (Finset.mem_image.mpr ⟨k', Finset.mem_filter.mpr ⟨Finset.mem_univ k', hwin'⟩, heq⟩)
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact (Finset.mem_filter.mp hβ).2 k' i' hki'' hwin'
    rw [hbij, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, himg_card]
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber, Finset.sum_const,
    smul_eq_mul]

private lemma card_allLuckyTuples_of_le {m n t : ℕ} (hmt : m ≤ t) :
    (allLuckyTuples m n t).card = n.descFactorial m := by
  induction m with
  | zero =>
    have huniv : allLuckyTuples 0 n t = Finset.univ := by ext α; simp [allLuckyTuples]
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_zero,
      Nat.descFactorial_zero]
  | succ m ih =>
    rw [card_allLuckyTuples_succ, ih (Nat.le_of_succ_le hmt),
      Nat.min_eq_left (Nat.le_of_succ_le hmt), Nat.descFactorial_succ, mul_comm]

/-- **Exact count of `t`-metered `(m, n)`-parking functions with `m` lucky cars**: for `t ≤ m`,
the number of `α ∈ MPF_{m,n}(t)` with `luckyCount t α = m` is
`n.descFactorial t * (n - t) ^ (m - t)`. -/
theorem card_meteredParkingFunctions_luckyCount_eq_self {m n t : ℕ} (htm : t ≤ m) :
    ((meteredParkingFunctions m n t).filter fun α ↦ luckyCount t α = m).card =
      n.descFactorial t * (n - t) ^ (m - t) := by
  rw [filter_luckyCount_eq_self_eq_allLuckyTuples]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htm
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero =>
    rw [Nat.add_zero, pow_zero, mul_one]
    exact card_allLuckyTuples_of_le (le_refl t)
  | succ d ih =>
    rw [Nat.add_succ, card_allLuckyTuples_succ, ih (Nat.le_add_right t d),
      Nat.min_eq_right (Nat.le_add_right t d), pow_succ, mul_assoc]

/-- **Factorial-quotient count of `t`-metered `(m, n)`-parking functions with `m` lucky cars**: for
`t ≤ m` and `t ≤ n`, the count equals `(n! / (n - t)!) * (n - t) ^ (m - t)`. -/
theorem card_meteredParkingFunctions_luckyCount_eq_self_div {m n t : ℕ} (htm : t ≤ m)
    (htn : t ≤ n) :
    ((meteredParkingFunctions m n t).filter fun α ↦ luckyCount t α = m).card =
      (n.factorial / (n - t).factorial) * (n - t) ^ (m - t) := by
  rw [card_meteredParkingFunctions_luckyCount_eq_self htm, Nat.descFactorial_eq_div htn]


end Papers.arxiv_2406_12941
