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

/-!
# Sequential `t`-Metered Parking Outcomes and `MPF_{m,n}(t)`

This module formalizes the sequential parking outcome map, active occupied-spot windows, success
predicate, finite set `MPF_{m,n}(t)`, and cardinality function `mpf_{m,n}(t)` for `t`-metered
`(m, n)`-parking functions on zero-indexed preference tuples `α : Fin m → Fin n` (representing
`1`-indexed preference lists in `[n]^m`), proved under standard Lean axioms.

## Main declarations

* `meteredOutcomePrefix`, `meteredOccupiedBefore`, `meteredOutcome`, `mem_meteredOccupiedBefore`,
  `meteredOutcome_eq_firstAvailableSpot`, `meteredOutcome_eq_some_iff`,
  `meteredOutcome_eq_none_iff`, `meteredOutcome_castLE`, `card_meteredOccupiedBefore_le_min`,
  `meteredOccupiedBefore_injective_window`: sequential `t`-metered outcome and active window API.
* `IsMeteredParkingFunction`, `meteredOutcomeSpot`, `meteredParkingFunctions`, `mpfCount`,
  `mpfCount_zero_left`, `mpfCount_one_left`: `t`-metered `(m, n)`-parking functions and base counts.
* `introExample57`, `classicalOutcome_introExample57`, `mem_meteredParkingFunctions_000`,
  `notMem_meteredParkingFunctions_001`: introductory sequential and `1`-metered examples.

## Source correspondence

* `main.tex` (`arXiv:2406.12941v1`):
  * Section 1 (`\label{fig:75example}`, introductory examples):
    `introExample57`, `classicalOutcome_introExample57`, `IsMeteredParkingFunction`,
    `meteredParkingFunctions`, `mpfCount`, `mem_meteredParkingFunctions_000`,
    `notMem_meteredParkingFunctions_001`.
  * Section 2: `meteredOutcome`, `meteredOccupiedBefore`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_12941

open Combinatorics

/-! ### Sequential `t`-metered parking outcomes and `MPF_{m,n}(t)` -/

private lemma card_fin_filter_Ico {N : ℕ} (a : ℕ) {b : ℕ} (hb : b ≤ N) :
    (Finset.univ.filter fun k : Fin N ↦ a ≤ k.1 ∧ k.1 < b).card = b - a := by
  rw [← Nat.card_Ico a b]
  refine Finset.card_bij (fun k _ ↦ k.1)
    (fun k hk ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hk).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun r hr ↦ ⟨⟨r, lt_of_lt_of_le (Finset.mem_Ico.mp hr).2 hb⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hr⟩, rfl⟩)

section MeteredOutcome

variable {t m' m n : ℕ}

/-- Prefix table of `t`-metered parking outcomes after the first `r` cars (`0 ≤ r`) have
sequentially attempted to park under preference tuple `α : Fin m → Fin n`. -/
def meteredOutcomePrefix (t : ℕ) {m n : ℕ} (α : Fin m → Fin n) : ℕ → Fin m → Option (Fin n)
  | 0 => fun _ ↦ none
  | r + 1 =>
    let prev := meteredOutcomePrefix t α r
    if hr : r < m then
      let occ : Finset (Fin n) :=
        (Finset.univ.filter fun k : Fin m ↦ k.1 < r ∧ r ≤ k.1 + t).biUnion fun k ↦
          (prev k).elim ∅ singleton
      fun i ↦ if i.1 = r then firstAvailableSpot occ (α ⟨r, hr⟩) else prev i
    else
      prev

/-- The finset of spots occupied on the street immediately before car `i : Fin m` attempts to park
under the `t`-metered parking scheme for `α : Fin m → Fin n`. -/
def meteredOccupiedBefore (t : ℕ) {m n : ℕ} (α : Fin m → Fin n) (i : Fin m) : Finset (Fin n) :=
  (Finset.univ.filter fun k : Fin m ↦ k.1 < i.1 ∧ i.1 ≤ k.1 + t).biUnion fun k ↦
    (meteredOutcomePrefix t α i.1 k).elim ∅ singleton

theorem meteredOccupiedBefore_def (t : ℕ) (α : Fin m → Fin n) (i : Fin m) :
    meteredOccupiedBefore t α i =
      (Finset.univ.filter fun k : Fin m ↦ k.1 < i.1 ∧ i.1 ≤ k.1 + t).biUnion fun k ↦
        (meteredOutcomePrefix t α i.1 k).elim ∅ singleton :=
  rfl

/-- Sequential parking outcome of a preference tuple `α : Fin m → Fin n` under a `t`-step meter:
car `i : Fin m` probes forward from `α i` past `meteredOccupiedBefore t α i`. -/
def meteredOutcome (t : ℕ) {m n : ℕ} (α : Fin m → Fin n) (i : Fin m) : Option (Fin n) :=
  firstAvailableSpot (meteredOccupiedBefore t α i) (α i)

theorem meteredOutcome_def (t : ℕ) (α : Fin m → Fin n) (i : Fin m) :
    meteredOutcome t α i = firstAvailableSpot (meteredOccupiedBefore t α i) (α i) :=
  rfl

/-- At step `i`, `meteredOutcome t α i` probes from `α i` against `meteredOccupiedBefore t α i`. -/
theorem meteredOutcome_eq_firstAvailableSpot (t : ℕ) (α : Fin m → Fin n) (i : Fin m) :
    meteredOutcome t α i = firstAvailableSpot (meteredOccupiedBefore t α i) (α i) :=
  rfl

private lemma mem_option_elim_singleton {β : Type*} {o : Option β} {p : β} :
    p ∈ o.elim (∅ : Finset β) singleton ↔ o = some p := by
  cases o <;> simp [eq_comm]

private lemma meteredOutcomePrefix_succ_of_lt (t : ℕ) (α : Fin m → Fin n) {k : Fin m} {r : ℕ}
    (hkr : k.1 < r) :
    meteredOutcomePrefix t α (r + 1) k = meteredOutcomePrefix t α r k := by
  by_cases hr : r < m <;> simp [meteredOutcomePrefix, hr, ne_of_lt hkr]

private lemma meteredOutcomePrefix_eq_meteredOutcome_of_lt (t : ℕ) (α : Fin m → Fin n) {k : Fin m}
    {r : ℕ} (hkr : k.1 < r) :
    meteredOutcomePrefix t α r k = meteredOutcome t α k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkr
  induction d with
  | zero =>
    have hk : k.1 < m := k.2
    simp only [meteredOutcomePrefix, hk, ↓reduceDIte, ↓reduceIte]
    rfl
  | succ d ih =>
    rw [Nat.add_succ, meteredOutcomePrefix_succ_of_lt t α (by omega)]
    exact ih (by omega)

/-- A spot `p` lies in `meteredOccupiedBefore t α i` if and only if some earlier car `k < i` whose
`t`-step meter has not yet expired (`i.1 ≤ k.1 + t`) parked at `p`. -/
@[simp, grind =]
theorem mem_meteredOccupiedBefore {α : Fin m → Fin n} {i : Fin m} {p : Fin n} :
    p ∈ meteredOccupiedBefore t α i ↔
      ∃ k : Fin m, k.1 < i.1 ∧ i.1 ≤ k.1 + t ∧ meteredOutcome t α k = some p := by
  rw [meteredOccupiedBefore_def, Finset.mem_biUnion]
  refine exists_congr fun k ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_option_elim_singleton]
  exact ⟨fun ⟨⟨hki, hwin⟩, hp⟩ ↦
    ⟨hki, hwin, (meteredOutcomePrefix_eq_meteredOutcome_of_lt t α hki).symm.trans hp⟩,
    fun ⟨hki, hwin, hp⟩ ↦
    ⟨⟨hki, hwin⟩, (meteredOutcomePrefix_eq_meteredOutcome_of_lt t α hki).trans hp⟩⟩

@[simp, grind =]
theorem meteredOccupiedBefore_zero (t : ℕ) (α : Fin m → Fin n) (hm : 0 < m) :
    meteredOccupiedBefore t α ⟨0, hm⟩ = ∅ := by
  ext p; simp

@[simp, grind =]
theorem meteredOutcome_zero (t : ℕ) (α : Fin m → Fin n) (hm : 0 < m) :
    meteredOutcome t α ⟨0, hm⟩ = some (α ⟨0, hm⟩) := by
  rw [meteredOutcome_eq_firstAvailableSpot, meteredOccupiedBefore_zero, firstAvailableSpot_empty]

/-- Pointwise characterization of `meteredOutcome t α i = some p`. -/
theorem meteredOutcome_eq_some_iff {α : Fin m → Fin n} {i : Fin m} {p : Fin n} :
    meteredOutcome t α i = some p ↔
      α i ≤ p ∧ p ∉ meteredOccupiedBefore t α i ∧
        ∀ s : Fin n, α i ≤ s → s < p → s ∈ meteredOccupiedBefore t α i := by
  rw [meteredOutcome_eq_firstAvailableSpot, firstAvailableSpot_eq_some_iff]

/-- Characterization of `meteredOutcome t α i = none`: every spot `s ≥ α i` is actively occupied. -/
theorem meteredOutcome_eq_none_iff {α : Fin m → Fin n} {i : Fin m} :
    meteredOutcome t α i = none ↔ ∀ s : Fin n, α i ≤ s → s ∈ meteredOccupiedBefore t α i := by
  rw [meteredOutcome_eq_firstAvailableSpot, firstAvailableSpot_eq_none_iff]

/-- `(meteredOutcome t α i).isSome` holds iff some spot `s ≥ α i` is unoccupied before car `i`. -/
theorem meteredOutcome_isSome_iff {α : Fin m → Fin n} {i : Fin m} :
    (meteredOutcome t α i).isSome ↔ ∃ s : Fin n, α i ≤ s ∧ s ∉ meteredOccupiedBefore t α i := by
  rw [meteredOutcome_eq_firstAvailableSpot, firstAvailableSpot_isSome_iff]

/-- If car `i` parks at spot `p` under `meteredOutcome t α`, then `α i ≤ p`. -/
theorem le_of_meteredOutcome_eq_some {α : Fin m → Fin n} {i : Fin m} {p : Fin n}
    (h : meteredOutcome t α i = some p) : α i ≤ p :=
  (meteredOutcome_eq_some_iff.mp h).1

/-- If car `i` parks at spot `p` under `meteredOutcome t α`, then `p` was not actively occupied when
car `i` arrived. -/
theorem notMem_meteredOccupiedBefore_of_eq_some {α : Fin m → Fin n} {i : Fin m} {p : Fin n}
    (h : meteredOutcome t α i = some p) : p ∉ meteredOccupiedBefore t α i :=
  (meteredOutcome_eq_some_iff.mp h).2.1

/-- Every spot in `[α i, p)` preceding `meteredOutcome t α i = some p` lies in
`meteredOccupiedBefore t α i`. -/
theorem mem_meteredOccupiedBefore_of_eq_some_of_lt {α : Fin m → Fin n} {i : Fin m} {p s : Fin n}
    (h : meteredOutcome t α i = some p) (hs : α i ≤ s) (hslt : s < p) :
    s ∈ meteredOccupiedBefore t α i :=
  (meteredOutcome_eq_some_iff.mp h).2.2 s hs hslt

/-- Window injectivity: two cars `k₁ < k₂` within `t` steps (`k₂.1 ≤ k₁.1 + t`) cannot both park in
the same spot `p`. -/
theorem meteredOccupiedBefore_injective_window {α : Fin m → Fin n} {k₁ k₂ : Fin m} {p : Fin n}
    (hlt : k₁ < k₂) (hwin : k₂.1 ≤ k₁.1 + t) (h₁ : meteredOutcome t α k₁ = some p)
    (h₂ : meteredOutcome t α k₂ = some p) : False :=
  notMem_meteredOccupiedBefore_of_eq_some h₂ (mem_meteredOccupiedBefore.mpr ⟨k₁, hlt, hwin, h₁⟩)

/-- Prefix congruence for `meteredOutcome`: agreeing on all cars `k ≤ i` preserves the `t`-metered
outcome of car `i`. -/
theorem meteredOutcome_congr_le {α β : Fin m → Fin n} {i : Fin m}
    (hαβ : ∀ k : Fin m, k ≤ i → α k = β k) :
    meteredOutcome t α i = meteredOutcome t β i := by
  induction hd : i.1 using Nat.strong_induction_on generalizing i with
  | _ d ih =>
    subst hd
    rw [meteredOutcome_eq_firstAvailableSpot, meteredOutcome_eq_firstAvailableSpot, hαβ i le_rfl]
    congr 1
    ext p
    simp only [mem_meteredOccupiedBefore]
    refine exists_congr fun k ↦ and_congr_right fun hk ↦ and_congr_right fun _ ↦ ?_
    rw [ih k.1 hk (fun r hr ↦ hαβ r (hr.trans (le_of_lt hk))) rfl]

/-- Strict-prefix congruence for `meteredOccupiedBefore`: agreeing on all cars `k < i` preserves the
active occupied spots before car `i`. -/
theorem meteredOccupiedBefore_congr_lt {α β : Fin m → Fin n} {i : Fin m}
    (hαβ : ∀ k : Fin m, k < i → α k = β k) :
    meteredOccupiedBefore t α i = meteredOccupiedBefore t β i := by
  ext p
  simp only [mem_meteredOccupiedBefore]
  refine exists_congr fun k ↦ and_congr_right fun hk ↦ and_congr_right fun _ ↦ ?_
  rw [meteredOutcome_congr_le (fun r hr ↦ hαβ r (lt_of_le_of_lt hr hk))]

/-- Prefix invariance for `meteredOutcome` along `Fin.castLE hm`. -/
@[simp, grind =]
theorem meteredOutcome_castLE (t : ℕ) (hm : m' ≤ m) (α : Fin m → Fin n) (i : Fin m') :
    meteredOutcome t (α ∘ Fin.castLE hm) i = meteredOutcome t α (Fin.castLE hm i) := by
  induction hd : i.1 using Nat.strong_induction_on generalizing i with
  | _ d ih =>
    subst hd
    rw [meteredOutcome_eq_firstAvailableSpot, meteredOutcome_eq_firstAvailableSpot,
      Function.comp_apply]
    congr 1
    ext p
    simp only [mem_meteredOccupiedBefore, Fin.val_castLE]
    constructor
    · rintro ⟨k, hk, hwin, hkp⟩
      exact ⟨Fin.castLE hm k, hk, hwin, (ih k.1 hk k rfl) ▸ hkp⟩
    · rintro ⟨k, hk, hwin, hkp⟩
      let k' : Fin m' := ⟨k.1, lt_trans hk i.2⟩
      have hcast : Fin.castLE hm k' = k := Fin.ext rfl
      refine ⟨k', hk, hwin, ?_⟩
      rw [ih k'.1 hk k' rfl, hcast]
      exact hkp

@[simp, grind =]
theorem meteredOccupiedBefore_castLE (t : ℕ) (hm : m' ≤ m) (α : Fin m → Fin n) (i : Fin m') :
    meteredOccupiedBefore t (α ∘ Fin.castLE hm) i =
      meteredOccupiedBefore t α (Fin.castLE hm i) := by
  ext p
  simp only [mem_meteredOccupiedBefore, Fin.val_castLE]
  constructor
  · rintro ⟨k, hk, hwin, hkp⟩
    rw [meteredOutcome_castLE] at hkp
    exact ⟨Fin.castLE hm k, hk, hwin, hkp⟩
  · rintro ⟨k, hk, hwin, hkp⟩
    let k' : Fin m' := ⟨k.1, lt_trans hk i.2⟩
    have hcast : Fin.castLE hm k' = k := Fin.ext rfl
    refine ⟨k', hk, hwin, ?_⟩
    rw [meteredOutcome_castLE, hcast]
    exact hkp

@[simp, grind =]
theorem meteredOutcome_castSucc (t : ℕ) (α : Fin (m + 1) → Fin n) (i : Fin m) :
    meteredOutcome t (α ∘ Fin.castSucc) i = meteredOutcome t α i.castSucc :=
  meteredOutcome_castLE t (Nat.le_succ m) α i

@[simp, grind =]
theorem meteredOccupiedBefore_castSucc (t : ℕ) (α : Fin (m + 1) → Fin n) (i : Fin m) :
    meteredOccupiedBefore t (α ∘ Fin.castSucc) i = meteredOccupiedBefore t α i.castSucc :=
  meteredOccupiedBefore_castLE t (Nat.le_succ m) α i

/-- Under a `1`-step meter, the active occupied set before car `i` (`0 < i.1`) is at most the single
spot occupied by the immediately preceding car `i - 1`. -/
theorem meteredOccupiedBefore_one_meter (α : Fin m → Fin n) {i : Fin m} (hi : 0 < i.1) :
    meteredOccupiedBefore 1 α i =
      (meteredOutcome 1 α ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩).elim ∅ singleton := by
  ext p
  simp only [mem_meteredOccupiedBefore, mem_option_elim_singleton]
  constructor
  · rintro ⟨k, hki, hwin, hkp⟩
    have hkeq : k = ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ := Fin.ext (by dsimp; omega)
    exact hkeq ▸ hkp
  · intro hp
    exact ⟨⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩, by dsimp; omega, by dsimp; omega, hp⟩

private lemma card_active_window_before (t : ℕ) (i : Fin m) :
    (Finset.univ.filter fun k : Fin m ↦ k.1 < i.1 ∧ i.1 ≤ k.1 + t).card = min i.1 t := by
  have hfilt : (Finset.univ.filter fun k : Fin m ↦ k.1 < i.1 ∧ i.1 ≤ k.1 + t) =
      Finset.univ.filter fun k : Fin m ↦ i.1 - t ≤ k.1 ∧ k.1 < i.1 := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hfilt, card_fin_filter_Ico (i.1 - t) (le_of_lt i.2)]
  omega

/-- At most `min i.1 t` spots are actively occupied when car `i` arrives under a `t`-step meter. -/
theorem card_meteredOccupiedBefore_le_min (t : ℕ) (α : Fin m → Fin n) (i : Fin m) :
    (meteredOccupiedBefore t α i).card ≤ min i.1 t := by
  have hbi : meteredOccupiedBefore t α i =
      (Finset.univ.filter fun k : Fin m ↦ k.1 < i.1 ∧ i.1 ≤ k.1 + t).biUnion fun k ↦
        (meteredOutcome t α k).elim ∅ singleton := by
    ext p
    simp only [mem_meteredOccupiedBefore, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_option_elim_singleton, and_assoc]
  rw [hbi, ← card_active_window_before t i]
  refine Finset.card_biUnion_le.trans ?_
  calc
    ∑ k ∈ Finset.univ.filter fun k : Fin m ↦ k.1 < i.1 ∧ i.1 ≤ k.1 + t,
        ((meteredOutcome t α k).elim (∅ : Finset (Fin n)) singleton).card
      ≤ ∑ _k ∈ Finset.univ.filter fun k : Fin m ↦ k.1 < i.1 ∧ i.1 ≤ k.1 + t, 1 :=
        Finset.sum_le_sum fun k _ ↦ by cases meteredOutcome t α k <;> simp
    _ = (Finset.univ.filter fun k : Fin m ↦ k.1 < i.1 ∧ i.1 ≤ k.1 + t).card := by simp

/-- At most `t` spots are actively occupied at any arrival step under a `t`-step meter. -/
theorem card_meteredOccupiedBefore_le (t : ℕ) (α : Fin m → Fin n) (i : Fin m) :
    (meteredOccupiedBefore t α i).card ≤ t :=
  (card_meteredOccupiedBefore_le_min t α i).trans (Nat.min_le_right i.1 t)

/-- If every car in the active `t`-window preceding `i` parked successfully, then exactly
`min i.1 t` spots are actively occupied before car `i`. -/
theorem card_meteredOccupiedBefore_eq_min_of_isSome {α : Fin m → Fin n} {i : Fin m}
    (h : ∀ k : Fin m, k.1 < i.1 → i.1 ≤ k.1 + t → (meteredOutcome t α k).isSome) :
    (meteredOccupiedBefore t α i).card = min i.1 t := by
  rw [← card_active_window_before t i]
  refine (Finset.card_bij
    (fun k hk ↦ (meteredOutcome t α k).get
      (h k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2))
    (fun k hk ↦ mem_meteredOccupiedBefore.mpr
      ⟨k, (Finset.mem_filter.mp hk).2.1, (Finset.mem_filter.mp hk).2.2, (Option.some_get _).symm⟩)
    (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
    (fun p hp ↦ ?_)).symm
  · obtain ⟨hk₁i, hwin₁⟩ := (Finset.mem_filter.mp hk₁).2
    obtain ⟨hk₂i, hwin₂⟩ := (Finset.mem_filter.mp hk₂).2
    have ho₁ : meteredOutcome t α k₁ =
        some ((meteredOutcome t α k₁).get (h k₁ hk₁i hwin₁)) := (Option.some_get _).symm
    have ho₂ : meteredOutcome t α k₂ =
        some ((meteredOutcome t α k₂).get (h k₂ hk₂i hwin₂)) := (Option.some_get _).symm
    rw [heq] at ho₁
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact False.elim (meteredOccupiedBefore_injective_window hlt (by omega) ho₁ ho₂)
    · rfl
    · exact False.elim (meteredOccupiedBefore_injective_window hgt (by omega) ho₂ ho₁)
  · obtain ⟨k, hki, hwin, hkp⟩ := mem_meteredOccupiedBefore.mp hp
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki, hwin⟩, by simp [hkp]⟩

end MeteredOutcome

/-! ### Predicate `IsMeteredParkingFunction`, finset `MPF_{m,n}(t)`, and count `mpf_{m,n}(t)` -/

/-- A preference tuple `α : Fin m → Fin n` is a *`t`-metered `(m, n)`-parking function* if every car
`i : Fin m` successfully finds a parking spot under the `t`-metered parking scheme. -/
def IsMeteredParkingFunction (t : ℕ) {m n : ℕ} (α : Fin m → Fin n) : Prop :=
  ∀ i : Fin m, (meteredOutcome t α i).isSome

theorem isMeteredParkingFunction_def (t : ℕ) {m n : ℕ} (α : Fin m → Fin n) :
    IsMeteredParkingFunction t α = ∀ i : Fin m, (meteredOutcome t α i).isSome :=
  rfl

theorem isMeteredParkingFunction_iff {t m n : ℕ} {α : Fin m → Fin n} :
    IsMeteredParkingFunction t α ↔ ∀ i : Fin m, (meteredOutcome t α i).isSome :=
  Iff.rfl

/-- Decidability instance for `IsMeteredParkingFunction`. -/
instance instDecidableIsMeteredParkingFunction (t : ℕ) {m n : ℕ} (α : Fin m → Fin n) :
    Decidable (IsMeteredParkingFunction t α) :=
  decidable_of_iff (∀ i : Fin m, (meteredOutcome t α i).isSome) isMeteredParkingFunction_iff.symm

/-- For `α` a `t`-metered parking function, `meteredOutcomeSpot t α hα i` is the spot in `Fin n`
where car `i` parks. -/
def meteredOutcomeSpot (t : ℕ) {m n : ℕ} (α : Fin m → Fin n) (hα : IsMeteredParkingFunction t α)
    (i : Fin m) : Fin n :=
  (meteredOutcome t α i).get (hα i)

theorem meteredOutcomeSpot_def (t : ℕ) {m n : ℕ} (α : Fin m → Fin n)
    (hα : IsMeteredParkingFunction t α) (i : Fin m) :
    meteredOutcomeSpot t α hα i = (meteredOutcome t α i).get (hα i) :=
  rfl

@[simp, grind =]
theorem meteredOutcome_eq_some_meteredOutcomeSpot (t : ℕ) {m n : ℕ} (α : Fin m → Fin n)
    (hα : IsMeteredParkingFunction t α) (i : Fin m) :
    meteredOutcome t α i = some (meteredOutcomeSpot t α hα i) := by
  rw [meteredOutcomeSpot_def]
  exact (Option.some_get (hα i)).symm

/-- Prefix closure: restricting a `t`-metered `(m, n)`-parking function to its first `m'` cars via
`Fin.castLE hm` yields a `t`-metered `(m', n)`-parking function. -/
theorem isMeteredParkingFunction_castLE {t m' m n : ℕ} (hm : m' ≤ m) {α : Fin m → Fin n}
    (hα : IsMeteredParkingFunction t α) :
    IsMeteredParkingFunction t (α ∘ Fin.castLE hm) := fun i ↦ by
  rw [meteredOutcome_castLE]
  exact hα (Fin.castLE hm i)

/-- Stepwise characterization of `IsMeteredParkingFunction` on `m + 1` cars. -/
theorem isMeteredParkingFunction_castSucc_iff {t m n : ℕ} {α : Fin (m + 1) → Fin n} :
    IsMeteredParkingFunction t α ↔
      IsMeteredParkingFunction t (α ∘ Fin.castSucc) ∧ (meteredOutcome t α (Fin.last m)).isSome := by
  refine ⟨fun hα ↦ ⟨isMeteredParkingFunction_castLE (Nat.le_succ m) hα, hα (Fin.last m)⟩, ?_⟩
  rintro ⟨hpref, hlast⟩ i
  refine Fin.lastCases hlast (fun r ↦ ?_) i
  rw [← meteredOutcome_castSucc]
  exact hpref r

/-- The finset `MPF_{m,n}(t)` of all `t`-metered `(m, n)`-parking functions `Fin m → Fin n`. -/
def meteredParkingFunctions (m n t : ℕ) : Finset (Fin m → Fin n) :=
  Finset.univ.filter (IsMeteredParkingFunction t)

theorem meteredParkingFunctions_def (m n t : ℕ) :
    meteredParkingFunctions m n t = Finset.univ.filter (IsMeteredParkingFunction t) :=
  rfl

@[simp, grind =]
theorem mem_meteredParkingFunctions {m n t : ℕ} {α : Fin m → Fin n} :
    α ∈ meteredParkingFunctions m n t ↔ IsMeteredParkingFunction t α := by
  simp [meteredParkingFunctions_def]

/-- The count `mpf_{m,n}(t) = |MPF_{m,n}(t)|` of `t`-metered `(m, n)`-parking functions. -/
def mpfCount (m n t : ℕ) : ℕ :=
  (meteredParkingFunctions m n t).card

theorem mpfCount_def (m n t : ℕ) :
    mpfCount m n t = (meteredParkingFunctions m n t).card :=
  rfl

/-- The empty preference tuple `Fin 0 → Fin n` is always a `t`-metered `(0, n)`-parking function. -/
theorem isMeteredParkingFunction_zero_left (t : ℕ) {n : ℕ} (α : Fin 0 → Fin n) :
    IsMeteredParkingFunction t α :=
  fun i ↦ Fin.elim0 i

@[simp, grind =]
theorem meteredParkingFunctions_zero_left (n t : ℕ) :
    meteredParkingFunctions 0 n t = Finset.univ := by
  ext α
  simp only [mem_meteredParkingFunctions, Finset.mem_univ, iff_true]
  exact isMeteredParkingFunction_zero_left t α

/-- Base count `mpf_{0,n}(t) = 1` for `0` cars. -/
@[simp, grind =]
theorem mpfCount_zero_left (n t : ℕ) : mpfCount 0 n t = 1 := by
  rw [mpfCount_def, meteredParkingFunctions_zero_left, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, pow_zero]

/-- Every single-car preference tuple `Fin 1 → Fin n` is a `t`-metered `(1, n)`-parking function. -/
theorem isMeteredParkingFunction_one_left (t : ℕ) {n : ℕ} (α : Fin 1 → Fin n) :
    IsMeteredParkingFunction t α := by
  intro i
  have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
  rw [hi, meteredOutcome_zero]
  rfl

@[simp, grind =]
theorem meteredParkingFunctions_one_left (n t : ℕ) :
    meteredParkingFunctions 1 n t = Finset.univ := by
  ext α
  simp only [mem_meteredParkingFunctions, Finset.mem_univ, iff_true]
  exact isMeteredParkingFunction_one_left t α

/-- Base count `mpf_{1,n}(t) = n` for `1` car on `n` spots. -/
@[simp, grind =]
theorem mpfCount_one_left (n t : ℕ) : mpfCount 1 n t = n := by
  rw [mpfCount_def, meteredParkingFunctions_one_left, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, pow_one]

/-- Positive introductory benchmark (`t = 1, m = 3, n = 2`): `![0, 0, 0]` (representing `(1, 1, 1)`)
belongs to `meteredParkingFunctions 3 2 1`. -/
theorem mem_meteredParkingFunctions_000 :
    (![0, 0, 0] : Fin 3 → Fin 2) ∈ meteredParkingFunctions 3 2 1 := by
  rw [mem_meteredParkingFunctions]; decide

/-- Negative introductory benchmark (`t = 1, m = 3, n = 2`): `![0, 0, 1]` (representing `(1, 1, 2)`)
does not belong to `meteredParkingFunctions 3 2 1`. -/
theorem notMem_meteredParkingFunctions_001 :
    (![0, 0, 1] : Fin 3 → Fin 2) ∉ meteredParkingFunctions 3 2 1 := by
  rw [mem_meteredParkingFunctions]; decide


/-- Zero-indexed `(5, 7)` preference tuple `![6, 4, 2, 2, 1]` corresponding to the `1`-indexed
preference list `(7, 5, 3, 3, 2)`. -/
def introExample57 : Fin 5 → Fin 7 := ![6, 4, 2, 2, 1]

/-- Sequential classical parking outcome of `introExample57`: cars `0, …, 4` park in spots
`![some 6, some 4, some 2, some 3, some 1]` (`1`-indexed `(7, 5, 3, 4, 2)`). -/
theorem classicalOutcome_introExample57 :
    classicalOutcome introExample57 = ![some 6, some 4, some 2, some 3, some 1] := by
  funext i
  fin_cases i <;> decide

end Papers.arxiv_2406_12941
