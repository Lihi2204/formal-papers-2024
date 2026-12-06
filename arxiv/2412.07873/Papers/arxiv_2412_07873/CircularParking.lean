module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steve Butler, Kimberly Hadaway,
   Victoria Lenius, Preston Martens, and Marshall Moats, "Lucky cars and lucky spots in parking
   functions", arXiv:2412.07873 (v1), https://arxiv.org/abs/2412.07873. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2412_07873.ParkingProcess

import Mathlib.Tactic.Ring

/-!
# Circular Greedy Parking on `ZMod (t + 1)` and Partial Parking Enumeration

Formalization of Pollak's circular parking model on `ZMod (t + 1)` and the enumeration of partial
parking functions `(t + 1 - s)(t + 1)^{s - 1}` for `s ≤ t` from Steve Butler, Kimberly Hadaway,
Victoria Lenius, Preston Martens, and Marshall Moats, *Lucky cars and lucky spots in parking
functions* (`lucky.tex`, `arXiv:2412.07873v1`, Sections 2–3).

## Main declarations

- **Circular greedy parking on `ZMod (t + 1)`**:
  `Papers.arxiv_2412_07873.circPrefixOccupied`,
  `Papers.arxiv_2412_07873.circParkedSpot`,
  `Papers.arxiv_2412_07873.circOccupied`,
  `Papers.arxiv_2412_07873.circParkedSpot_add_const`,
  `Papers.arxiv_2412_07873.circOccupied_add_const`,
  `Papers.arxiv_2412_07873.IsCircLucky`,
  `Papers.arxiv_2412_07873.isCircLucky_add_const`,
  `Papers.arxiv_2412_07873.embedZModPartial`,
  `Papers.arxiv_2412_07873.exists_mem_partialParkingFunctions_iff_notMem_circOccupied`,
  `Papers.arxiv_2412_07873.isCircLucky_embedZModPartial_iff`,
  `Papers.arxiv_2412_07873.existsUnique_shift_notMem_circOccupied`.
- **Partial parking function enumeration**:
  `Papers.arxiv_2412_07873.mul_card_partialParkingFunctions`,
  `Papers.arxiv_2412_07873.card_partialParkingFunctions_rat`,
  `Papers.arxiv_2412_07873.card_partialParkingFunctions`.

## Source correspondence

Anchored to `lucky.tex` (`arXiv:2412.07873v1`):
- Section 2 (`lucky.tex:69-89`): circular parking model on `ZMod (n + 1)` and
  cyclic shift representatives avoiding the extra spot.
- Proposition 3.1 (`lucky.tex:170-172`): partial parking function enumeration
  `(t + 1 - s)(t + 1)^{s - 1}` for `s ≤ t`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_07873

open Combinatorics

/-! ### Circular greedy parking on `ZMod (t + 1)` and partial parking enumeration -/

section CircularParking

/-- The set of spots in `ZMod (t + 1)` occupied after the first `m` cars of
`y : Fin s → ZMod (t + 1)` park sequentially around the circle. -/
@[nolint defsWithUnderscore]
def circPrefixOccupied {s t : ℕ} (y : Fin s → ZMod (t + 1)) : ℕ → Finset (ZMod (t + 1))
  | 0 => ∅
  | m + 1 =>
    let prev := circPrefixOccupied y m
    if hm : m < s then
      let cands := Finset.univ.filter fun d : Fin (t + 1) ↦
        y ⟨m, hm⟩ + (d.1 : ZMod (t + 1)) ∉ prev
      if h : cands.Nonempty then
        insert (y ⟨m, hm⟩ + ((cands.min' h).1 : ZMod (t + 1))) prev
      else prev
    else prev

/-- The circular parked spot of car `i : Fin s` under preferences `y : Fin s → ZMod (t + 1)`. -/
@[nolint defsWithUnderscore]
def circParkedSpot {s t : ℕ} (y : Fin s → ZMod (t + 1)) (i : Fin s) : ZMod (t + 1) :=
  let prev := circPrefixOccupied y i.1
  let cands := Finset.univ.filter fun d : Fin (t + 1) ↦
    y i + (d.1 : ZMod (t + 1)) ∉ prev
  if h : cands.Nonempty then y i + ((cands.min' h).1 : ZMod (t + 1)) else y i

/-- The set of all spots in `ZMod (t + 1)` occupied after all `s` cars park circularly. -/
@[nolint defsWithUnderscore]
def circOccupied {s t : ℕ} (y : Fin s → ZMod (t + 1)) : Finset (ZMod (t + 1)) :=
  circPrefixOccupied y s

/-- Before any car enters the circular street, no spot is occupied. -/
@[simp, grind =]
theorem circPrefixOccupied_zero {s t : ℕ} (y : Fin s → ZMod (t + 1)) :
    circPrefixOccupied y 0 = ∅ := by
  rw [circPrefixOccupied]

/-- Definitional unfolding of `Papers.arxiv_2412_07873.circOccupied`. -/
theorem circOccupied_def {s t : ℕ} (y : Fin s → ZMod (t + 1)) :
    circOccupied y = circPrefixOccupied y s := by
  rw [circOccupied]

private theorem card_circPrefixOccupied_le {s t : ℕ} (y : Fin s → ZMod (t + 1)) (m : ℕ) :
    (circPrefixOccupied y m).card ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [circPrefixOccupied]
    dsimp only
    split_ifs
    · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ih)
    · exact ih.trans (Nat.le_succ m)
    · exact ih.trans (Nat.le_succ m)

private theorem circCands_nonempty {s t : ℕ} (hst : s ≤ t) (y : Fin s → ZMod (t + 1))
    (i : Fin s) :
    (Finset.univ.filter fun d : Fin (t + 1) ↦
      y i + (d.1 : ZMod (t + 1)) ∉ circPrefixOccupied y i.1).Nonempty := by
  have hcard : (circPrefixOccupied y i.1).card < (Finset.univ : Finset (ZMod (t + 1))).card := by
    rw [Finset.card_univ, ZMod.card]
    have hi := i.isLt
    have hle := card_circPrefixOccupied_le y i.1
    omega
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨⟨(z - y i).val, ZMod.val_lt _⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  simpa [ZMod.natCast_zmod_val] using hz

/-- Step recurrence for `Papers.arxiv_2412_07873.circPrefixOccupied` when `s ≤ t` and `m < s`. -/
theorem circPrefixOccupied_succ {s t : ℕ} (hst : s ≤ t) (y : Fin s → ZMod (t + 1))
    {m : ℕ} (hm : m < s) :
    circPrefixOccupied y (m + 1) =
      insert (circParkedSpot y ⟨m, hm⟩) (circPrefixOccupied y m) := by
  rw [circPrefixOccupied, dite_eq_left hm, circParkedSpot]
  rw [dite_eq_left (circCands_nonempty hst y ⟨m, hm⟩),
    dite_eq_left (circCands_nonempty hst y ⟨m, hm⟩)]

/-- For `s ≤ t`, car `i` parks in a spot not already in `circPrefixOccupied y i.1`. -/
theorem circParkedSpot_notMem_circPrefixOccupied {s t : ℕ} (hst : s ≤ t)
    (y : Fin s → ZMod (t + 1)) (i : Fin s) :
    circParkedSpot y i ∉ circPrefixOccupied y i.1 := by
  have hne := circCands_nonempty hst y i
  rw [circParkedSpot, dite_eq_left hne]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

/-- For `s ≤ t`, `z ∈ circPrefixOccupied y m` if and only if some car `r` with `r.1 < m` parks
circularly in `z`. -/
theorem mem_circPrefixOccupied_iff {s t : ℕ} (hst : s ≤ t) (y : Fin s → ZMod (t + 1))
    (m : ℕ) (z : ZMod (t + 1)) :
    z ∈ circPrefixOccupied y m ↔ ∃ r : Fin s, r.1 < m ∧ circParkedSpot y r = z := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hm : m < s
    · rw [circPrefixOccupied_succ hst y hm, Finset.mem_insert, ih]
      constructor
      · rintro (rfl | ⟨r, hr, hpark⟩)
        · exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, rfl⟩
        · exact ⟨r, Nat.lt_succ_of_lt hr, hpark⟩
      · rintro ⟨r, hr, hpark⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
        · exact Or.inr ⟨r, hlt, hpark⟩
        · have hreq : r = ⟨m, hm⟩ := Fin.ext heq
          exact Or.inl (hreq ▸ hpark.symm)
    · have hsame : circPrefixOccupied y (m + 1) = circPrefixOccupied y m := by
        rw [circPrefixOccupied]
        exact dite_eq_right hm
      rw [hsame, ih]
      refine exists_congr fun r ↦ ?_
      have hrs : r.1 < m ↔ r.1 < m + 1 := by
        have hr := r.isLt
        omega
      exact and_congr_left fun _ ↦ hrs

/-- For `s ≤ t`, `z ∈ circOccupied y` if and only if some car parks circularly in `z`. -/
theorem mem_circOccupied_iff {s t : ℕ} (hst : s ≤ t) (y : Fin s → ZMod (t + 1))
    (z : ZMod (t + 1)) : z ∈ circOccupied y ↔ ∃ r : Fin s, circParkedSpot y r = z := by
  rw [circOccupied_def, mem_circPrefixOccupied_iff hst]
  refine exists_congr fun r ↦ ?_
  simp [r.isLt]

/-- Monotonicity of `Papers.arxiv_2412_07873.circPrefixOccupied` in the step index when
`s ≤ t`. -/
theorem circPrefixOccupied_mono {s t : ℕ} (hst : s ≤ t) (y : Fin s → ZMod (t + 1))
    {m n : ℕ} (hmn : m ≤ n) : circPrefixOccupied y m ⊆ circPrefixOccupied y n := by
  intro z hz
  obtain ⟨r, hr, hpark⟩ := (mem_circPrefixOccupied_iff hst y m z).mp hz
  exact (mem_circPrefixOccupied_iff hst y n z).mpr ⟨r, lt_of_lt_of_le hr hmn, hpark⟩

/-- Every prefix occupied set is a subset of `Papers.arxiv_2412_07873.circOccupied y` when
`s ≤ t`. -/
theorem circPrefixOccupied_subset_circOccupied {s t : ℕ} (hst : s ≤ t)
    (y : Fin s → ZMod (t + 1)) (m : ℕ) : circPrefixOccupied y m ⊆ circOccupied y := by
  intro z hz
  obtain ⟨r, _, hpark⟩ := (mem_circPrefixOccupied_iff hst y m z).mp hz
  exact (mem_circOccupied_iff hst y z).mpr ⟨r, hpark⟩

/-- Exact cardinality of `circPrefixOccupied y m` for `m ≤ s ≤ t`. -/
theorem card_circPrefixOccupied_of_le {s t : ℕ} (hst : s ≤ t) (y : Fin s → ZMod (t + 1))
    {m : ℕ} (hm : m ≤ s) : (circPrefixOccupied y m).card = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < s := hm
    rw [circPrefixOccupied_succ hst y hm_lt,
      Finset.card_insert_of_notMem (circParkedSpot_notMem_circPrefixOccupied hst y ⟨m, hm_lt⟩),
      ih hm_lt.le]

/-- When `s ≤ t`, exactly `i.1` spots are occupied before car `i` arrives on the circle. -/
theorem card_circPrefixOccupied {s t : ℕ} (hst : s ≤ t) (y : Fin s → ZMod (t + 1)) (i : Fin s) :
    (circPrefixOccupied y i.1).card = i.1 :=
  card_circPrefixOccupied_of_le hst y i.isLt.le

/-- When `s ≤ t`, exactly `s` spots are occupied after all cars park on the circle. -/
theorem card_circOccupied {s t : ℕ} (hst : s ≤ t) (y : Fin s → ZMod (t + 1)) :
    (circOccupied y).card = s :=
  card_circPrefixOccupied_of_le hst y le_rfl

/-- When `s ≤ t`, the circular parked-spot map `circParkedSpot y` is injective. -/
theorem circParkedSpot_injective {s t : ℕ} (hst : s ≤ t) (y : Fin s → ZMod (t + 1)) :
    Function.Injective (circParkedSpot y) := by
  intro i₁ i₂ h
  rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq | hgt
  · have hmem : circParkedSpot y i₂ ∈ circPrefixOccupied y i₂.1 :=
      (mem_circPrefixOccupied_iff hst y i₂.1 (circParkedSpot y i₂)).mpr ⟨i₁, hlt, h⟩
    exact absurd hmem (circParkedSpot_notMem_circPrefixOccupied hst y i₂)
  · exact Fin.ext heq
  · have hmem : circParkedSpot y i₁ ∈ circPrefixOccupied y i₁.1 :=
      (mem_circPrefixOccupied_iff hst y i₁.1 (circParkedSpot y i₁)).mpr ⟨i₂, hgt, h.symm⟩
    exact absurd hmem (circParkedSpot_notMem_circPrefixOccupied hst y i₁)

/-- When `s ≤ t`, car `i` parks circularly at `y i + d` if and only if `d` is the offset of
minimal `ZMod.val` such that `y i + d ∉ circPrefixOccupied y i.1`. -/
theorem circParkedSpot_eq_iff {s t : ℕ} (hst : s ≤ t) (y : Fin s → ZMod (t + 1)) (i : Fin s)
    (d : ZMod (t + 1)) :
    circParkedSpot y i = y i + d ↔
      y i + d ∉ circPrefixOccupied y i.1 ∧
        ∀ d' : ZMod (t + 1), d'.val < d.val → y i + d' ∈ circPrefixOccupied y i.1 := by
  let cands := Finset.univ.filter fun e : Fin (t + 1) ↦
    y i + (e.1 : ZMod (t + 1)) ∉ circPrefixOccupied y i.1
  have hne : cands.Nonempty := circCands_nonempty hst y i
  let dFin : Fin (t + 1) := ⟨d.val, ZMod.val_lt d⟩
  have hdFin_cast : (dFin.1 : ZMod (t + 1)) = d := ZMod.natCast_zmod_val d
  rw [circParkedSpot]
  change (if h : cands.Nonempty then y i + ((cands.min' h).1 : ZMod (t + 1)) else y i) =
      y i + d ↔ _
  rw [dite_eq_left hne]
  constructor
  · intro h
    have hmin_cast : ((cands.min' hne).1 : ZMod (t + 1)) = d := add_left_cancel h
    have hmin : cands.min' hne = dFin := by
      apply Fin.ext
      have := congrArg ZMod.val hmin_cast
      simpa [ZMod.val_natCast_of_lt (cands.min' hne).isLt, dFin] using this
    refine ⟨?_, fun d' hd' ↦ ?_⟩
    · have hmem := (Finset.mem_filter.mp (Finset.min'_mem cands hne)).2
      rwa [hmin_cast] at hmem
    · by_contra hnot
      let d'Fin : Fin (t + 1) := ⟨d'.val, ZMod.val_lt d'⟩
      have hd'mem : d'Fin ∈ cands := Finset.mem_filter.mpr
        ⟨Finset.mem_univ d'Fin, by simpa [d'Fin, ZMod.natCast_zmod_val] using hnot⟩
      have hle : cands.min' hne ≤ d'Fin := Finset.min'_le cands d'Fin hd'mem
      rw [hmin] at hle
      exact not_lt_of_ge (show dFin.1 ≤ d'Fin.1 from hle) hd'
  · rintro ⟨hdnot, hprev⟩
    have hdmem : dFin ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_univ dFin, by simpa [hdFin_cast] using hdnot⟩
    have hmin_eq : cands.min' hne = dFin := by
      refine le_antisymm (Finset.min'_le cands dFin hdmem) ?_
      by_contra hlt
      have hm_lt : (cands.min' hne).1 < d.val := not_le.mp hlt
      have hm_mem := (Finset.mem_filter.mp (Finset.min'_mem cands hne)).2
      have hm_val : ((cands.min' hne).1 : ZMod (t + 1)).val = (cands.min' hne).1 :=
        ZMod.val_natCast_of_lt (cands.min' hne).isLt
      exact hm_mem (hprev _ (hm_val.symm ▸ hm_lt))
    rw [hmin_eq, hdFin_cast]

private theorem circCands_add_const {s t : ℕ} (y : Fin s → ZMod (t + 1)) (c : ZMod (t + 1))
    (m : ℕ) (hm : m < s)
    (hprev : circPrefixOccupied (fun i ↦ y i + c) m = (circPrefixOccupied y m).image (· + c)) :
    (Finset.univ.filter fun d : Fin (t + 1) ↦
        (y ⟨m, hm⟩ + c) + (d.1 : ZMod (t + 1)) ∉ circPrefixOccupied (fun i ↦ y i + c) m) =
      Finset.univ.filter fun d : Fin (t + 1) ↦
        y ⟨m, hm⟩ + (d.1 : ZMod (t + 1)) ∉ circPrefixOccupied y m := by
  ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hprev, Finset.mem_image]
  refine not_congr ⟨?_, fun h ↦ ⟨_, h, by ring⟩⟩
  rintro ⟨z, hz, hzc⟩
  have hzeq : z = y ⟨m, hm⟩ + (d.1 : ZMod (t + 1)) := by
    apply add_right_cancel (b := c)
    rw [hzc]
    ring
  exact hzeq ▸ hz

/-- Circular occupied prefix sets are equivariant under uniform shifts on `ZMod (t + 1)`. -/
theorem circPrefixOccupied_add_const {s t : ℕ} (y : Fin s → ZMod (t + 1)) (c : ZMod (t + 1))
    (m : ℕ) :
    circPrefixOccupied (fun i ↦ y i + c) m = (circPrefixOccupied y m).image (· + c) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [circPrefixOccupied, circPrefixOccupied]
    dsimp only
    by_cases hm : m < s
    · rw [dite_eq_left hm, dite_eq_left hm]
      have hcands := circCands_add_const y c m hm ih
      rw [hcands, ih]
      split_ifs with h
      · rw [Finset.image_insert]
        congr 1
        ring
      · rfl
    · rw [dite_eq_right hm, dite_eq_right hm, ih]

/-- Circular parked spots are equivariant under uniform shifts on `ZMod (t + 1)`. -/
theorem circParkedSpot_add_const {s t : ℕ} (y : Fin s → ZMod (t + 1)) (c : ZMod (t + 1))
    (i : Fin s) : circParkedSpot (fun j ↦ y j + c) i = circParkedSpot y i + c := by
  rw [circParkedSpot, circParkedSpot]
  have hcands := circCands_add_const y c i.1 i.isLt (circPrefixOccupied_add_const y c i.1)
  rw [hcands]
  split_ifs with h
  · ring
  · rfl

/-- The circular occupied set is equivariant under uniform shifts on `ZMod (t + 1)`. -/
theorem circOccupied_add_const {s t : ℕ} (y : Fin s → ZMod (t + 1)) (c : ZMod (t + 1)) :
    circOccupied (fun i ↦ y i + c) = (circOccupied y).image (· + c) :=
  circPrefixOccupied_add_const y c s

/-- Car `i` is circularly lucky for `y : Fin s → ZMod (t + 1)` if it parks in its preferred
spot `y i`. -/
@[nolint defsWithUnderscore]
def IsCircLucky {s t : ℕ} (y : Fin s → ZMod (t + 1)) (i : Fin s) : Prop :=
  circParkedSpot y i = y i

/-- Definitional unfolding of `Papers.arxiv_2412_07873.IsCircLucky`. -/
theorem isCircLucky_def {s t : ℕ} (y : Fin s → ZMod (t + 1)) (i : Fin s) :
    IsCircLucky y i = (circParkedSpot y i = y i) := by
  rw [IsCircLucky]

/-- Characterization of `Papers.arxiv_2412_07873.IsCircLucky`. -/
theorem isCircLucky_iff {s t : ℕ} (y : Fin s → ZMod (t + 1)) (i : Fin s) :
    IsCircLucky y i ↔ circParkedSpot y i = y i := by
  rw [IsCircLucky]

/-- Decidability instance for `Papers.arxiv_2412_07873.IsCircLucky`. -/
@[nolint defsWithUnderscore]
instance instDecidableIsCircLucky {s t : ℕ} (y : Fin s → ZMod (t + 1)) (i : Fin s) :
    Decidable (IsCircLucky y i) :=
  decidable_of_iff (circParkedSpot y i = y i) (isCircLucky_iff y i).symm

/-- For `s ≤ t`, car `i` is circularly lucky if and only if `y i` is unoccupied when car `i`
arrives. -/
theorem isCircLucky_iff_notMem_circPrefixOccupied {s t : ℕ} (hst : s ≤ t)
    (y : Fin s → ZMod (t + 1)) (i : Fin s) :
    IsCircLucky y i ↔ y i ∉ circPrefixOccupied y i.1 := by
  rw [isCircLucky_iff]
  have h := circParkedSpot_eq_iff hst y i 0
  rw [add_zero] at h
  rw [h]
  simp

/-- Circular luckiness of car `i` is invariant under uniform shifts on `ZMod (t + 1)`. -/
@[simp]
theorem isCircLucky_add_const {s t : ℕ} (y : Fin s → ZMod (t + 1)) (c : ZMod (t + 1))
    (i : Fin s) : IsCircLucky (fun j ↦ y j + c) i ↔ IsCircLucky y i := by
  rw [isCircLucky_iff, isCircLucky_iff, circParkedSpot_add_const, add_left_inj]

/-- Canonical embedding of linear preferences `Fin s → Fin t` into `Fin s → ZMod (t + 1)`. -/
@[nolint defsWithUnderscore]
def embedZModPartial {s t : ℕ} (x : Fin s → Fin t) : Fin s → ZMod (t + 1) :=
  fun i ↦ ((x i).1 : ZMod (t + 1))

/-- Definitional unfolding of `Papers.arxiv_2412_07873.embedZModPartial`. -/
theorem embedZModPartial_def {s t : ℕ} (x : Fin s → Fin t) :
    embedZModPartial x = fun i ↦ ((x i).1 : ZMod (t + 1)) := by
  unfold embedZModPartial
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2412_07873.embedZModPartial`. -/
@[simp, grind =]
theorem embedZModPartial_apply {s t : ℕ} (x : Fin s → Fin t) (i : Fin s) :
    embedZModPartial x i = ((x i).1 : ZMod (t + 1)) := by
  rw [embedZModPartial_def]

/-- `Papers.arxiv_2412_07873.embedZModPartial` is injective. -/
theorem embedZModPartial_injective {s t : ℕ} :
    Function.Injective (@embedZModPartial s t) := by
  intro x₁ x₂ h
  funext i
  have hi := congrArg ZMod.val (congrFun h i)
  rw [embedZModPartial_apply, embedZModPartial_apply,
    ZMod.val_natCast_of_lt (Nat.lt_succ_of_lt (x₁ i).isLt),
    ZMod.val_natCast_of_lt (Nat.lt_succ_of_lt (x₂ i).isLt)] at hi
  exact Fin.ext hi

private theorem circ_coupling_of_partial {s t : ℕ} {x : Fin s → Fin t}
    (hx : IsPartialParkingFunction x) :
    (∀ m : ℕ, circPrefixOccupied (embedZModPartial x) m =
      (parkPrefixOccupied x m).image (fun k : Fin t ↦ (k.1 : ZMod (t + 1)))) ∧
    (∀ (i : Fin s) (k : Fin t), parkOutcome x i = some k →
      circParkedSpot (embedZModPartial x) i = (k.1 : ZMod (t + 1))) := by
  have hst : s ≤ t := hx.le
  have hinj : Function.Injective (fun k : Fin t ↦ (k.1 : ZMod (t + 1))) := by
    intro k₁ k₂ h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (Nat.lt_succ_of_lt k₁.isLt),
      ZMod.val_natCast_of_lt (Nat.lt_succ_of_lt k₂.isLt)] at hv
    exact Fin.ext hv
  have hstep : ∀ (m : ℕ),
      (circPrefixOccupied (embedZModPartial x) m =
        (parkPrefixOccupied x m).image (fun k : Fin t ↦ (k.1 : ZMod (t + 1)))) →
      ∀ (i : Fin s) (k : Fin t), i.1 = m → parkOutcome x i = some k →
        circParkedSpot (embedZModPartial x) i = (k.1 : ZMod (t + 1)) := by
    intro m ih i k him hpo
    subst him
    rcases (parkOutcome_eq_some_iff x i k).mp hpo with ⟨hknot, hxik, hprev⟩
    let d : ZMod (t + 1) := ((k.1 - (x i).1 : ℕ) : ZMod (t + 1))
    have hd_lt : k.1 - (x i).1 < t + 1 := by have hk := k.isLt; omega
    have hd_val : d.val = k.1 - (x i).1 := ZMod.val_natCast_of_lt hd_lt
    have hsum : embedZModPartial x i + d = (k.1 : ZMod (t + 1)) := by
      rw [embedZModPartial_apply]; dsimp only [d]; rw [← Nat.cast_add]
      have hle : (x i).1 ≤ k.1 := hxik; rw [Nat.add_sub_cancel' hle]
    have heq_iff := circParkedSpot_eq_iff hst (embedZModPartial x) i d
    rw [hsum] at heq_iff
    rw [heq_iff]
    refine ⟨?_, fun d' hd' ↦ ?_⟩
    · rw [ih, Finset.mem_image]
      rintro ⟨k', hk', heq⟩
      exact hknot ((hinj heq) ▸ hk')
    · rw [hd_val] at hd'
      have hd'_lt : (x i).1 + d'.val < k.1 := by omega
      let j : Fin t := ⟨(x i).1 + d'.val, lt_trans hd'_lt k.isLt⟩
      have hj_mem : j ∈ parkPrefixOccupied x i.1 :=
        hprev j (show (x i).1 ≤ j.1 by dsimp only [j]; omega) hd'_lt
      rw [ih, Finset.mem_image]
      exact ⟨j, hj_mem, by rw [embedZModPartial_apply, ← ZMod.natCast_zmod_val d', ← Nat.cast_add]⟩
  have hprefix : ∀ m : ℕ, circPrefixOccupied (embedZModPartial x) m =
      (parkPrefixOccupied x m).image (fun k : Fin t ↦ (k.1 : ZMod (t + 1))) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      by_cases hm : m < s
      · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (isPartialParkingFunction_iff.mp hx ⟨m, hm⟩)
        have hpark := hstep m ih ⟨m, hm⟩ k rfl hk
        rw [circPrefixOccupied_succ hst _ hm, ih, parkPrefixOccupied_succ, dite_eq_left hm, hk,
          Finset.image_insert, hpark]
      · rw [show circPrefixOccupied (embedZModPartial x) (m + 1) =
              circPrefixOccupied (embedZModPartial x) m from by
            rw [circPrefixOccupied, dite_eq_right hm],
          show parkPrefixOccupied x (m + 1) = parkPrefixOccupied x m from by
            rw [parkPrefixOccupied_succ, dite_eq_right hm], ih]
  exact ⟨hprefix, fun i k hpo ↦ hstep i.1 (hprefix i.1) i k rfl hpo⟩

private theorem circ_step_of_notMem_circOccupied {s t : ℕ} (hst : s ≤ t)
    {y : Fin s → ZMod (t + 1)} (hnot : (t : ZMod (t + 1)) ∉ circOccupied y)
    {x : Fin s → Fin t} (hx_embed : embedZModPartial x = y) (i : Fin s)
    (hpre : circPrefixOccupied y i.1 =
      (parkPrefixOccupied x i.1).image (fun k : Fin t ↦ (k.1 : ZMod (t + 1)))) :
    ∃ k : Fin t, parkOutcome x i = some k ∧ circParkedSpot y i = (k.1 : ZMod (t + 1)) := by
  have hpark_mem : circParkedSpot y i ∈ circOccupied y :=
    (mem_circOccupied_iff hst y (circParkedSpot y i)).mpr ⟨i, rfl⟩
  let d : ZMod (t + 1) := circParkedSpot y i - y i
  have hsum_d : y i + d = circParkedSpot y i := by dsimp only [d]; ring
  have hd_spec := (circParkedSpot_eq_iff hst y i d).mp hsum_d.symm
  have hxi_val : (y i).val = (x i).1 := by
    rw [← hx_embed, embedZModPartial_apply, ZMod.val_natCast_of_lt (Nat.lt_succ_of_lt (x i).isLt)]
  have hsum_lt : (x i).1 + d.val < t := by
    by_contra hge
    let d_t : ZMod (t + 1) := ((t - (x i).1 : ℕ) : ZMod (t + 1))
    have hdt_val : d_t.val = t - (x i).1 := ZMod.val_natCast_of_lt (by omega)
    have hdt_sum : y i + d_t = (t : ZMod (t + 1)) := by
      rw [← ZMod.natCast_zmod_val (y i), hxi_val]
      dsimp only [d_t]; rw [← Nat.cast_add, Nat.add_sub_cancel' (x i).isLt.le]
    rcases eq_or_lt_of_le (show d_t.val ≤ d.val by rw [hdt_val]; omega) with heq | hlt
    · have hdeq : d_t = d := by
        rw [← ZMod.natCast_zmod_val d_t, ← ZMod.natCast_zmod_val d, heq]
      exact hnot ((show circParkedSpot y i = (t : ZMod (t + 1)) by
        rw [← hsum_d, ← hdeq, hdt_sum]) ▸ hpark_mem)
    · exact hnot (circPrefixOccupied_subset_circOccupied hst y i.1 (hdt_sum ▸ hd_spec.2 d_t hlt))
  let k : Fin t := ⟨(x i).1 + d.val, hsum_lt⟩
  have hpark_eq : circParkedSpot y i = (k.1 : ZMod (t + 1)) := by
    rw [← hsum_d, ← ZMod.natCast_zmod_val (y i), hxi_val, ← ZMod.natCast_zmod_val d,
      ← Nat.cast_add]
  have hk_not : k ∉ parkPrefixOccupied x i.1 := fun hkmem ↦
    hd_spec.1 (hsum_d ▸ hpark_eq ▸ (hpre ▸ Finset.mem_image_of_mem _ hkmem))
  refine ⟨k, ?_, hpark_eq⟩
  rw [parkOutcome_eq_some_iff]
  refine ⟨hk_not, show (x i).1 ≤ k.1 by dsimp only [k]; omega, fun j hj_ge hj_lt ↦ ?_⟩
  let d' : ZMod (t + 1) := ((j.1 - (x i).1 : ℕ) : ZMod (t + 1))
  have hd'_val : d'.val = j.1 - (x i).1 :=
    ZMod.val_natCast_of_lt (by have hj := j.isLt; omega)
  have hd'_lt_d : d'.val < d.val := by have hj_lt' : j.1 < (x i).1 + d.val := hj_lt; omega
  have hd'_sum : y i + d' = (j.1 : ZMod (t + 1)) := by
    rw [← ZMod.natCast_zmod_val (y i), hxi_val]
    dsimp only [d']; rw [← Nat.cast_add, Nat.add_sub_cancel' hj_ge]
  have hj_circ : (j.1 : ZMod (t + 1)) ∈ circPrefixOccupied y i.1 :=
    hd'_sum ▸ hd_spec.2 d' hd'_lt_d
  rw [hpre, Finset.mem_image] at hj_circ
  obtain ⟨j', hj', hj'eq⟩ := hj_circ
  have hv := congrArg ZMod.val hj'eq
  rw [ZMod.val_natCast_of_lt (Nat.lt_succ_of_lt j'.isLt),
    ZMod.val_natCast_of_lt (Nat.lt_succ_of_lt j.isLt)] at hv
  exact (Fin.ext hv) ▸ hj'

/-- For `s ≤ t`, a circular preference vector `y : Fin s → ZMod (t + 1)` arises from a linear
partial parking function via `embedZModPartial` if and only if the extra spot `(t : ZMod (t + 1))`
is unoccupied after all `s` cars park. -/
theorem exists_mem_partialParkingFunctions_iff_notMem_circOccupied {s t : ℕ} (hst : s ≤ t)
    (y : Fin s → ZMod (t + 1)) :
    (∃ x ∈ partialParkingFunctions s t, embedZModPartial x = y) ↔
      (t : ZMod (t + 1)) ∉ circOccupied y := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hprefix := (circ_coupling_of_partial (mem_partialParkingFunctions.mp hx)).1 s
    rw [circOccupied_def, hprefix, Finset.mem_image]
    rintro ⟨k, _, hkt⟩
    have hv := congrArg ZMod.val hkt
    rw [ZMod.val_natCast_of_lt (Nat.lt_succ_of_lt k.isLt),
      ZMod.val_natCast_of_lt (Nat.lt_succ_self t)] at hv
    have hk := k.isLt
    omega
  · intro hnot
    have hy_mem : ∀ i : Fin s, y i ∈ circOccupied y := by
      intro i
      by_cases hpre : y i ∈ circPrefixOccupied y i.1
      · exact circPrefixOccupied_subset_circOccupied hst y i.1 hpre
      · have hlucky : circParkedSpot y i = y i :=
          (isCircLucky_iff_notMem_circPrefixOccupied hst y i).mpr hpre
        exact (mem_circOccupied_iff hst y (y i)).mpr ⟨i, hlucky⟩
    have hy_lt : ∀ i : Fin s, (y i).val < t := by
      intro i
      have hlt := ZMod.val_lt (y i)
      by_contra hge
      have hval : (y i).val = t := by omega
      have hyeq : y i = (t : ZMod (t + 1)) := by
        rw [← ZMod.natCast_zmod_val (y i), hval]
      exact hnot (hyeq ▸ hy_mem i)
    let x : Fin s → Fin t := fun i ↦ ⟨(y i).val, hy_lt i⟩
    have hx_embed : embedZModPartial x = y := by
      funext i
      simp [embedZModPartial, x]
    have hstep_inv : ∀ m ≤ s,
        circPrefixOccupied y m =
          (parkPrefixOccupied x m).image (fun k : Fin t ↦ (k.1 : ZMod (t + 1))) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hm_lt : m < s := hm
        have ih' := ih hm_lt.le
        obtain ⟨k, hpo, hpark_eq⟩ :=
          circ_step_of_notMem_circOccupied hst hnot hx_embed ⟨m, hm_lt⟩ ih'
        rw [circPrefixOccupied_succ hst y hm_lt, ih', parkPrefixOccupied_succ,
          dite_eq_left hm_lt, hpo, Finset.image_insert, hpark_eq]
    have hx_pf : IsPartialParkingFunction x :=
      (isPartialParkingFunction_iff).mpr fun r ↦ by
        obtain ⟨kr, hpor, _⟩ := circ_step_of_notMem_circOccupied hst hnot hx_embed r
          (hstep_inv r.1 r.isLt.le)
        exact Option.isSome_iff_exists.mpr ⟨kr, hpor⟩
    exact ⟨x, mem_partialParkingFunctions.mpr hx_pf, hx_embed⟩

/-- For a parking function `x : Fin n → Fin n`, car `i` is circularly lucky under
`embedZModPartial x` if and only if car `i` is lucky under `x`. -/
theorem isCircLucky_embedZModPartial_iff {n : ℕ} {x : Fin n → Fin n}
    (hx : x ∈ parkingFunctions n) (i : Fin n) :
    IsCircLucky (embedZModPartial x) i ↔ IsLuckyCar x i := by
  have hxpf : IsParkingFunction x := mem_parkingFunctions.mp hx
  have hpx : IsPartialParkingFunction x :=
    (isPartialParkingFunction_iff_isParkingFunction x).mpr hxpf
  have hpo := parkOutcome_eq_some_parkedSpot hxpf i
  have hpark := (circ_coupling_of_partial hpx).2 i (parkedSpot x i) hpo
  rw [isCircLucky_iff, hpark, embedZModPartial_apply, isLuckyCar_iff_parkedSpot_eq hxpf i]
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (Nat.lt_succ_of_lt (parkedSpot x i).isLt),
      ZMod.val_natCast_of_lt (Nat.lt_succ_of_lt (x i).isLt)] at hv
    exact Fin.ext hv
  · intro h
    rw [h]

private theorem card_filter_shift_notMem_circOccupied {s t : ℕ} (hst : s ≤ t)
    (y : Fin s → ZMod (t + 1)) :
    (Finset.univ.filter fun c : ZMod (t + 1) ↦
      (t : ZMod (t + 1)) ∉ circOccupied (fun i ↦ y i + c)).card = t + 1 - s := by
  have hsub : circOccupied y ⊆ Finset.univ := Finset.subset_univ _
  have hsdiff : (Finset.univ \ circOccupied y).card = t + 1 - s := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, ZMod.card, card_circOccupied hst y]
  rw [← hsdiff]
  refine Finset.card_bij (fun c _ ↦ (t : ZMod (t + 1)) - c) (fun c hc ↦ ?_)
    (fun c₁ _ c₂ _ h ↦ ?_) (fun z hz ↦ ?_)
  · rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hmem ↦ (Finset.mem_filter.mp hc).2 ?_⟩
    rw [circOccupied_add_const, Finset.mem_image]
    exact ⟨(t : ZMod (t + 1)) - c, hmem, by ring⟩
  · have h' := congrArg (fun u ↦ (t : ZMod (t + 1)) - u) h
    simpa using h'
  · refine ⟨(t : ZMod (t + 1)) - z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ring⟩
    rw [circOccupied_add_const, Finset.mem_image]
    rintro ⟨w, hw, hweq⟩
    have hzw : w = z := by
      apply add_right_cancel (b := (t : ZMod (t + 1)) - z)
      rw [hweq]
      ring
    exact (Finset.mem_sdiff.mp hz).2 (hzw ▸ hw)

/-- For every circular preference vector `y : Fin n → ZMod (n + 1)`, there exists a unique shift
`c : ZMod (n + 1)` such that spot `(n : ZMod (n + 1))` remains unoccupied after all `n` cars
park. -/
theorem existsUnique_shift_notMem_circOccupied {n : ℕ} (y : Fin n → ZMod (n + 1)) :
    ∃! c : ZMod (n + 1), (n : ZMod (n + 1)) ∉ circOccupied (fun i ↦ y i + c) := by
  let F := Finset.univ.filter fun c : ZMod (n + 1) ↦
    (n : ZMod (n + 1)) ∉ circOccupied (fun i ↦ y i + c)
  have hcard : F.card = 1 := by
    have h := card_filter_shift_notMem_circOccupied (le_rfl : n ≤ n) y
    simpa [F] using h
  obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hcard
  refine ⟨c₀, ?_, fun c hc ↦ ?_⟩
  · have hmem : c₀ ∈ F := hc₀.symm ▸ Finset.mem_singleton_self c₀
    exact (Finset.mem_filter.mp hmem).2
  · have hmem : c ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
    rw [hc₀, Finset.mem_singleton] at hmem
    exact hmem

/-- Multiplicative form of the partial parking function count: for `s ≤ t`,
`(t + 1) * (partialParkingFunctions s t).card = (t + 1 - s) * (t + 1) ^ s`. -/
theorem mul_card_partialParkingFunctions {s t : ℕ} (hst : s ≤ t) :
    (t + 1) * (partialParkingFunctions s t).card = (t + 1 - s) * (t + 1) ^ s := by
  classical
  let S : Finset ((Fin s → ZMod (t + 1)) × ZMod (t + 1)) :=
    (Finset.univ ×ˢ Finset.univ).filter fun yc ↦
      (t : ZMod (t + 1)) ∉ circOccupied (fun i ↦ yc.1 i + yc.2)
  have hleft : S.card = (t + 1) * (partialParkingFunctions s t).card := by
    have hprod : ((partialParkingFunctions s t) ×ˢ (Finset.univ : Finset (ZMod (t + 1)))).card =
        (t + 1) * (partialParkingFunctions s t).card := by
      rw [Finset.card_product, Finset.card_univ, ZMod.card, mul_comm]
    rw [← hprod]
    refine (Finset.card_bij
      (fun (xc : (Fin s → Fin t) × ZMod (t + 1)) _ ↦
        (fun i ↦ embedZModPartial xc.1 i - xc.2, xc.2))
      (fun xc hxc ↦ by
        have hx : xc.1 ∈ partialParkingFunctions s t := (Finset.mem_product.mp hxc).1
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
        have hrew : (fun i ↦ (embedZModPartial xc.1 i - xc.2) + xc.2) = embedZModPartial xc.1 := by
          funext i; ring
        rw [hrew]
        exact (exists_mem_partialParkingFunctions_iff_notMem_circOccupied hst
          (embedZModPartial xc.1)).mp ⟨xc.1, hx, rfl⟩)
      (fun xc₁ _ xc₂ _ h ↦ by
        have hc : xc₁.2 = xc₂.2 := (Prod.ext_iff.mp h).2
        have hf : embedZModPartial xc₁.1 = embedZModPartial xc₂.1 := by
          funext i
          have hi := congrFun (Prod.ext_iff.mp h).1 i
          dsimp only at hi; rw [hc] at hi; exact sub_left_inj.mp hi
        exact Prod.ext (embedZModPartial_injective hf) hc)
      (fun yc hyc ↦ by
        have hnot : (t : ZMod (t + 1)) ∉ circOccupied (fun i ↦ yc.1 i + yc.2) :=
          (Finset.mem_filter.mp hyc).2
        obtain ⟨x, hx, hxy⟩ :=
          (exists_mem_partialParkingFunctions_iff_notMem_circOccupied hst _).mpr hnot
        refine ⟨(x, yc.2), Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, Prod.ext ?_ rfl⟩
        funext i; have hi := congrFun hxy i; dsimp only at hi ⊢; rw [hi]; ring)).symm
  have hright : S.card = (t + 1 - s) * (t + 1) ^ s := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := S)
      (t := (Finset.univ : Finset (Fin s → ZMod (t + 1)))) (fun _ _ ↦ Finset.mem_univ _)
    have hterm : ∀ y ∈ (Finset.univ : Finset (Fin s → ZMod (t + 1))),
        (S.filter fun yc ↦ yc.1 = y).card = t + 1 - s := fun y _ ↦ by
      rw [← card_filter_shift_notMem_circOccupied hst y]
      refine Finset.card_bij (fun yc _ ↦ yc.2)
        (fun yc hyc ↦ by
          obtain ⟨hycS, hfst⟩ := Finset.mem_filter.mp hyc
          have hnot := (Finset.mem_filter.mp hycS).2
          rw [hfst] at hnot
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
        (fun yc₁ hyc₁ yc₂ hyc₂ h ↦
          Prod.ext ((Finset.mem_filter.mp hyc₁).2.trans (Finset.mem_filter.mp hyc₂).2.symm) h)
        (fun c hc ↦ ⟨(y, c), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            (Finset.mem_filter.mp hc).2⟩, rfl⟩, rfl⟩)
    rw [hfib, Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul, mul_comm]
  exact hleft.symm.trans hright

/-- Rational-valued formula for the number of partial parking functions of `s` cars on `t` spots
for all `s ≤ t`: `((partialParkingFunctions s t).card : ℚ) = (t + 1 - s) * (t + 1) ^ (s - 1)`. -/
theorem card_partialParkingFunctions_rat {s t : ℕ} (hst : s ≤ t) :
    ((partialParkingFunctions s t).card : ℚ) =
      ((t + 1 - s : ℕ) : ℚ) * (t + 1 : ℚ) ^ ((s : ℤ) - 1) := by
  have hmul : ((t + 1 : ℚ) * ((partialParkingFunctions s t).card : ℚ)) =
      ((t + 1 - s : ℕ) : ℚ) * (t + 1 : ℚ) ^ (s : ℤ) := by
    have hnat := congrArg (Nat.cast (R := ℚ)) (mul_card_partialParkingFunctions hst)
    push_cast at hnat
    simpa [zpow_natCast] using hnat
  have hne : (t + 1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero t
  have hpow : (t + 1 : ℚ) ^ (s : ℤ) = (t + 1 : ℚ) * (t + 1 : ℚ) ^ ((s : ℤ) - 1) := by
    conv_lhs => rw [show (s : ℤ) = 1 + ((s : ℤ) - 1) by ring]
    rw [zpow_add₀ hne, zpow_one]
  rw [hpow] at hmul
  exact mul_left_cancel₀ hne (hmul.trans (by ring))

/-- Natural-number formula for the number of partial parking functions of `s` cars on `t` spots
when `1 ≤ s ≤ t`: `(partialParkingFunctions s t).card = (t + 1 - s) * (t + 1) ^ (s - 1)`. -/
theorem card_partialParkingFunctions {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) :
    (partialParkingFunctions s t).card = (t + 1 - s) * (t + 1) ^ (s - 1) := by
  have hmul := mul_card_partialParkingFunctions hst
  have hpow : (t + 1) ^ s = (t + 1) * (t + 1) ^ (s - 1) := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega]
    rw [pow_succ']
  rw [hpow] at hmul
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos t) (hmul.trans (mul_left_comm _ _ _))

end CircularParking

end Papers.arxiv_2412_07873
