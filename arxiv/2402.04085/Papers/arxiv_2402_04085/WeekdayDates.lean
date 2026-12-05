module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwara Nantomah, "On Gauss Calendar Formula:
   An Application of Modular Arithmetic", arXiv:2402.04085 (v1),
   https://arxiv.org/abs/2402.04085v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2402_04085.Codes
public import Papers.arxiv_2402_04085.GaussFormula
public import Std.Time.Date.PlainDate

import all Std.Time.Date.PlainDate
import all Std.Time.Date.Unit.Day
import all Std.Time.Date.Unit.Month
import all Std.Time.Date.Unit.Weekday
import all Std.Time.Date.Unit.Year
import all Std.Time.Internal.Bounded
import all Std.Time.Internal.UnitVal
import Mathlib.Tactic.Ring

/-!
# Dates of Particular Weekdays of a Month

This module formalizes Section 4 and Concluding Remark (b) of Kwara Nantomah's note *On Gauss
Calendar Formula: An Application of Modular Arithmetic* (`arXiv:2402.04085v1`), including the
modular formula for dates of a given weekday in a month (`Proposition \ref{prop:Nantomah-DF}`),
the repaired first valid date and complete sorted list of matching dates in the month, the
restriction to Gregorian dates (`≥ 1582-10-15`), and all four worked examples from Section 4.

## Main declarations

- `nantomahDateCode`, `nantomahDateRaw`: the modular weekday-date formula `D ≡ W - (M + C + Y)`
  (`eqn:Nant-DF-1`, `+ 1` for leap-year January/February in `eqn:Nant-DF-2`).
- `weekday_eq_iff_day_mod_seven`: exact equivalence `date.weekday = w` iff
  `(date.day.val : ZMod 7) = nantomahDateCode date.year date.month w`.
- `firstWeekdayDayNat`, `firstWeekdayDate`, `weekdayDatesInMonth`: the repaired first valid
  calendar day (`1..7`, mapping `0 ↦ 7`), its validity and minimality, and the sorted list of
  all matching dates in a given `(year, month)`.
- `weekday_eq_iff_day_mod_seven_nat`, `firstWeekdayDate_gregorian`,
  `weekdayDatesInMonth_gregorian`: Concluding Remark (b) on Gregorian dates (`IsGregorianDate`).
- `example_1998_12_saturdays`, `example_1718_07_fridays`, `example_1972_01_wednesdays`,
  `example_2080_02_sundays`: all four worked examples from Section 4 (with `example_2080_02_sundays`
  recording the corrected remainder `4` matching the Sundays `[4, 11, 18, 25]`).

## Source correspondence

- Proposition (`prop:Nantomah-DF`, `eqn:Nant-DF-1`, `eqn:Nant-DF-2`, `main.tex:443-452`):
  `nantomahDateCode`, `nantomahDateCode_eq_unadjusted`, `nantomahDateCode_eq_leapJanFeb`,
  `weekday_eq_iff_day_mod_seven`, `weekday_eq_iff_day_mod_seven_nat`.
- Remark (`main.tex:456-458`): `firstWeekdayDayNat`, `firstWeekdayDate`,
  `firstWeekdayDate_weekday`, `firstWeekdayDate_minimal`, `weekdayDatesInMonth`,
  `weekdayDatesInMonth_mem_iff`.
- Examples (`main.tex:461-522`): `example_1998_12_saturdays`, `example_1718_07_fridays`,
  `example_1972_01_wednesdays`, `example_2080_02_sundays`.
- Concluding Remark (b) (`main.tex:535`): `weekday_eq_iff_day_mod_seven_nat`,
  `firstWeekdayDate_gregorian`, `weekdayDatesInMonth_gregorian`.

## Formalization Notes

See `Papers/arxiv_2402_04085/Errata.lean` and `README.md#formalization-notes` for formal
counterexamples to the `0 mod 7` boundary in `prop:Nantomah-DF` / Remark 4.2 and the `-2`
arithmetic slip in Example 4.6 (`2080-02`).
-/

public section

namespace Papers.arxiv_2402_04085

open Std.Time

/-! ### Formula for Dates of Particular Weekdays (`prop:Nantomah-DF`) -/

/-- Modular residue in `ZMod 7` of the day of the month for weekday `w` in year `y` and
month `m`, inverting Gauss' calendar formula. -/
def nantomahDateCode (y : Year.Offset) (m : Month.Ordinal) (w : Weekday) : ZMod 7 :=
  let c : ℤ := y.toInt.ediv 100
  let y₂ : ℕ := (y.toInt.emod 100).toNat
  weekdayCode w - (effectiveMonthCode y.isLeap m + centuryCode c + yearCode y₂)

theorem nantomahDateCode_def (y : Year.Offset) (m : Month.Ordinal) (w : Weekday) :
    nantomahDateCode y m w =
      weekdayCode w -
        (effectiveMonthCode y.isLeap m + centuryCode (y.toInt.ediv 100) +
          yearCode (y.toInt.emod 100).toNat) := by
  rw [nantomahDateCode]

/-- Unadjusted weekday-date formula `D = [W - (M + C + Y)] mod 7` outside leap-year January
and February. -/
theorem nantomahDateCode_eq_unadjusted {y : Year.Offset} {m : Month.Ordinal} (w : Weekday)
    (h : ¬ (y.isLeap = true ∧ (m = .january ∨ m = .february))) :
    nantomahDateCode y m w =
      weekdayCode w -
        (monthCode m + centuryCode (y.toInt.ediv 100) +
          yearCode (y.toInt.emod 100).toNat) := by
  rw [nantomahDateCode_def, effectiveMonthCode_def, ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]

/-- Leap-year January/February weekday-date formula `D = [W - (M + C + Y) + 1] mod 7`. -/
theorem nantomahDateCode_eq_leapJanFeb {y : Year.Offset} {m : Month.Ordinal} (w : Weekday)
    (h : y.isLeap = true ∧ (m = .january ∨ m = .february)) :
    nantomahDateCode y m w =
      weekdayCode w -
        (monthCode m + centuryCode (y.toInt.ediv 100) +
          yearCode (y.toInt.emod 100).toNat) + 1 := by
  rw [nantomahDateCode_def, effectiveMonthCode_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
  ring

/-- Literal natural-number remainder `[W - (M + C + Y)] mod 7` (with `+ 1` for leap-year
January/February) in `{0, ..., 6}`. -/
def nantomahDateRaw (y : ℕ) (m : Month.Ordinal) (w : Weekday) : ℕ :=
  let sum : ℤ := monthCodeNat m + centuryCodeNat (y / 100) + yearCodeNat (y % 100)
  if (Year.Offset.ofNat y).isLeap = true ∧ (m = .january ∨ m = .february) then
    (((weekdayCodeNat w : ℤ) - sum + 1) % 7).toNat
  else
    (((weekdayCodeNat w : ℤ) - sum) % 7).toNat

theorem nantomahDateRaw_def (y : ℕ) (m : Month.Ordinal) (w : Weekday) :
    nantomahDateRaw y m w =
      let sum : ℤ := monthCodeNat m + centuryCodeNat (y / 100) + yearCodeNat (y % 100)
      if (Year.Offset.ofNat y).isLeap = true ∧ (m = .january ∨ m = .february) then
        (((weekdayCodeNat w : ℤ) - sum + 1) % 7).toNat
      else
        (((weekdayCodeNat w : ℤ) - sum) % 7).toNat := by
  rw [nantomahDateRaw]

/-- Every literal remainder `nantomahDateRaw y m w` lies strictly below `7`. -/
theorem nantomahDateRaw_lt_seven (y : ℕ) (m : Month.Ordinal) (w : Weekday) :
    nantomahDateRaw y m w < 7 := by
  rw [nantomahDateRaw_def]
  dsimp only
  split_ifs <;> omega

private theorem zmod_emod_seven_cast (a : ℤ) : ((a % 7 : ℤ) : ZMod 7) = (a : ZMod 7) := by
  have hd : a = 7 * (a / 7) + a % 7 := by omega
  have hc := congrArg (Int.cast (R := ZMod 7)) hd
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] at hc
  have h7 : (7 : ZMod 7) = 0 := by decide
  rw [h7, zero_mul, zero_add] at hc
  exact hc.symm

/-- For every nonnegative year `0 ≤ y.toInt`, the canonical representative
`(nantomahDateCode y m w).val` coincides with `nantomahDateRaw y.toInt.toNat m w`. -/
theorem nantomahDateCode_val_eq_raw {y : Year.Offset} (hy : 0 ≤ y.toInt)
    (m : Month.Ordinal) (w : Weekday) :
    (nantomahDateCode y m w).val = nantomahDateRaw y.toInt.toNat m w := by
  have hyEq : (y.toInt.toNat : ℤ) = y.toInt := Int.toNat_of_nonneg hy
  have hofNat : Year.Offset.ofNat y.toInt.toNat = y := by
    change (y.toInt.toNat : ℤ) = y.toInt
    exact hyEq
  have hcEq : y.toInt.ediv 100 = (y.toInt.toNat / 100 : ℕ) := by
    change y.toInt / 100 = _
    rw [← hyEq, Int.natCast_ediv]
    rfl
  have hmEq : (y.toInt.emod 100).toNat = y.toInt.toNat % 100 := by
    change (y.toInt % 100).toNat = _
    rw [← hyEq]
    omega
  have hwZ : weekdayCode w = (weekdayCodeNat w : ZMod 7) := by
    rw [← weekdayCode_val, ZMod.natCast_zmod_val]
  have hcast : (nantomahDateRaw y.toInt.toNat m w : ZMod 7) = nantomahDateCode y m w := by
    rw [nantomahDateRaw_def, nantomahDateCode_def, effectiveMonthCode_def, hofNat, hcEq, hmEq,
      centuryCode_natCast, yearCode_eq_yearCodeNat, monthCode_def, hwZ]
    dsimp only
    split_ifs with hleap
    · have hn : 0 ≤ ((weekdayCodeNat w : ℤ) -
          (monthCodeNat m + centuryCodeNat (y.toInt.toNat / 100) +
            yearCodeNat (y.toInt.toNat % 100)) + 1) % 7 := Int.emod_nonneg _ (by decide)
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hn, zmod_emod_seven_cast]
      push_cast
      ring
    · have hn : 0 ≤ ((weekdayCodeNat w : ℤ) -
          (monthCodeNat m + centuryCodeNat (y.toInt.toNat / 100) +
            yearCodeNat (y.toInt.toNat % 100))) % 7 := Int.emod_nonneg _ (by decide)
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hn, zmod_emod_seven_cast]
      push_cast
      ring
  rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (nantomahDateRaw_lt_seven _ m w)]

/-- A date `date : PlainDate` has weekday `w` if and only if its day satisfies
`(date.day.val : ZMod 7) = nantomahDateCode date.year date.month w`. -/
theorem weekday_eq_iff_day_mod_seven (date : PlainDate) (w : Weekday) :
    date.weekday = w ↔ (date.day.val : ZMod 7) = nantomahDateCode date.year date.month w := by
  rw [← weekdayCode_inj, ← gaussWeekdayCode_eq_weekdayCode, gaussWeekdayCode_def,
    nantomahDateCode_def]
  constructor <;> intro h
  · rw [← h]
    ring
  · rw [h]
    ring

/-! ### Repaired First Date and All Matching Dates in a Month -/

/-- Repaired first day number `1..7` of weekday `w` in year `y` and month `m`, mapping residue
`0` to `7`. -/
def firstWeekdayDayNat (y : Year.Offset) (m : Month.Ordinal) (w : Weekday) : ℕ :=
  let r := (nantomahDateCode y m w).val
  if r = 0 then 7 else r

theorem firstWeekdayDayNat_def (y : Year.Offset) (m : Month.Ordinal) (w : Weekday) :
    firstWeekdayDayNat y m w =
      let r := (nantomahDateCode y m w).val
      if r = 0 then 7 else r := by
  rw [firstWeekdayDayNat]

/-- The repaired first day `firstWeekdayDayNat y m w` satisfies `1 ≤ d ≤ 7`. -/
theorem firstWeekdayDayNat_bounds (y : Year.Offset) (m : Month.Ordinal) (w : Weekday) :
    1 ≤ firstWeekdayDayNat y m w ∧ firstWeekdayDayNat y m w ≤ 7 := by
  rw [firstWeekdayDayNat_def]
  dsimp only
  have hlt : (nantomahDateCode y m w).val < 7 := ZMod.val_lt _
  split_ifs <;> omega

/-- When `nantomahDateRaw` is nonzero for a nonnegative year `y`, it coincides with
`firstWeekdayDayNat`. -/
theorem firstWeekdayDayNat_eq_raw_of_ne_zero {y : Year.Offset} (hy : 0 ≤ y.toInt)
    {m : Month.Ordinal} {w : Weekday} (hpos : nantomahDateRaw y.toInt.toNat m w ≠ 0) :
    firstWeekdayDayNat y m w = nantomahDateRaw y.toInt.toNat m w := by
  rw [firstWeekdayDayNat_def, nantomahDateCode_val_eq_raw hy]
  exact ite_eq_right_iff.mpr (fun h ↦ absurd h hpos)

/-- When `nantomahDateRaw` vanishes for a nonnegative year `y`, the first valid date of weekday `w`
is `7`. -/
theorem firstWeekdayDayNat_eq_seven_of_zero {y : Year.Offset} (hy : 0 ≤ y.toInt)
    {m : Month.Ordinal} {w : Weekday} (hz : nantomahDateRaw y.toInt.toNat m w = 0) :
    firstWeekdayDayNat y m w = 7 := by
  rw [firstWeekdayDayNat_def, nantomahDateCode_val_eq_raw hy, hz]
  rfl

/-- Modular residue in `ZMod 7` of `firstWeekdayDayNat y m w` agrees with `nantomahDateCode`. -/
theorem firstWeekdayDayNat_cast (y : Year.Offset) (m : Month.Ordinal) (w : Weekday) :
    (firstWeekdayDayNat y m w : ZMod 7) = nantomahDateCode y m w := by
  rw [firstWeekdayDayNat_def]
  dsimp only
  split_ifs with hr
  · rw [← ZMod.natCast_zmod_val (nantomahDateCode y m w), hr]
    decide
  · exact ZMod.natCast_zmod_val _

/-- Repaired first calendar day `Day.Ordinal` in `{1, ..., 7}` for weekday `w` in year `y`,
month `m`. -/
def firstWeekdayDate (y : Year.Offset) (m : Month.Ordinal) (w : Weekday) : Day.Ordinal :=
  ⟨(firstWeekdayDayNat y m w : ℤ), by
    have hb := firstWeekdayDayNat_bounds y m w
    omega⟩

@[simp] theorem firstWeekdayDate_val (y : Year.Offset) (m : Month.Ordinal) (w : Weekday) :
    (firstWeekdayDate y m w).val = (firstWeekdayDayNat y m w : ℤ) := by
  rfl

/-- `firstWeekdayDate y m w` is always a valid calendar day in month `m` of year `y`. -/
theorem firstWeekdayDate_valid (y : Year.Offset) (m : Month.Ordinal) (w : Weekday) :
    y.Valid m (firstWeekdayDate y m w) := by
  change (firstWeekdayDate y m w).val ≤ (m.days y.isLeap).val
  have h27 : (27 : ℤ) < (m.days y.isLeap).val := Month.Ordinal.days_gt_27 y.isLeap m
  have hb := firstWeekdayDayNat_bounds y m w
  rw [firstWeekdayDate_val]
  omega

/-- The constructed `firstWeekdayDate y m w` has weekday `w`. -/
theorem firstWeekdayDate_weekday (y : Year.Offset) (m : Month.Ordinal) (w : Weekday) :
    (PlainDate.mk y m (firstWeekdayDate y m w) (firstWeekdayDate_valid y m w)).weekday = w := by
  rw [weekday_eq_iff_day_mod_seven]
  dsimp only
  rw [firstWeekdayDate_val]
  push_cast
  exact firstWeekdayDayNat_cast y m w

/-- Every date `d` in `(y, m)` whose weekday is `w` satisfies `d₀ ≤ d` and `d = d₀ + 7 * k`
for a unique `k : ℕ`, where `d₀ = firstWeekdayDate y m w`. -/
theorem firstWeekdayDate_minimal {y : Year.Offset} {m : Month.Ordinal} {w : Weekday}
    {d : Day.Ordinal} (hd : y.Valid m d)
    (hw : (PlainDate.mk y m d hd).weekday = w) :
    (firstWeekdayDate y m w).val ≤ d.val ∧
      ∃ k : ℕ, d.val = (firstWeekdayDate y m w).val + 7 * (k : ℤ) := by
  rw [weekday_eq_iff_day_mod_seven] at hw
  dsimp only at hw
  have hcong : ((d.val - (firstWeekdayDate y m w).val : ℤ) : ZMod 7) = 0 := by
    rw [Int.cast_sub, firstWeekdayDate_val]
    push_cast
    rw [hw, firstWeekdayDayNat_cast, sub_self]
  have hdvd : (7 : ℤ) ∣ d.val - (firstWeekdayDate y m w).val :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hcong
  rcases hdvd with ⟨q, hq⟩
  rw [firstWeekdayDate_val] at hq
  have hb := firstWeekdayDayNat_bounds y m w
  have hd1 : 1 ≤ d.val := d.property.1
  have hq0 : 0 ≤ q := by omega
  refine ⟨by rw [firstWeekdayDate_val]; omega, q.toNat, ?_⟩
  have hqn : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq0
  rw [firstWeekdayDate_val, hqn]
  omega

/-- The sorted list of all day numbers in month `m` of year `y` having weekday `w`, obtained by
starting at `firstWeekdayDayNat y m w` and stepping by `7` while `≤ (m.days y.isLeap).val`. -/
def weekdayDatesInMonth (y : Year.Offset) (m : Month.Ordinal) (w : Weekday) : List ℕ :=
  let d0 := firstWeekdayDayNat y m w
  let last := (m.days y.isLeap).val.toNat
  (List.range ((last - d0) / 7 + 1)).map (fun k ↦ d0 + 7 * k)

theorem weekdayDatesInMonth_def (y : Year.Offset) (m : Month.Ordinal) (w : Weekday) :
    weekdayDatesInMonth y m w =
      let d0 := firstWeekdayDayNat y m w
      let last := (m.days y.isLeap).val.toNat
      (List.range ((last - d0) / 7 + 1)).map (fun k ↦ d0 + 7 * k) := by
  rw [weekdayDatesInMonth]

/-- `weekdayDatesInMonth y m w` is strictly increasing. -/
theorem weekdayDatesInMonth_pairwise_lt (y : Year.Offset) (m : Month.Ordinal) (w : Weekday) :
    (weekdayDatesInMonth y m w).Pairwise (· < ·) := by
  rw [weekdayDatesInMonth_def]
  exact (List.pairwise_lt_range.map _ (fun a b hab ↦ by omega))

/-- The head of `weekdayDatesInMonth y m w` is `firstWeekdayDayNat y m w`. -/
theorem weekdayDatesInMonth_head? (y : Year.Offset) (m : Month.Ordinal) (w : Weekday) :
    (weekdayDatesInMonth y m w).head? = some (firstWeekdayDayNat y m w) := by
  rw [weekdayDatesInMonth_def]
  dsimp only
  rw [List.range_succ_eq_map, List.map_cons, List.head?_cons]
  rfl

/-- Every entry in `weekdayDatesInMonth y m w` is a valid day number in `(y, m)`. -/
theorem weekdayDatesInMonth_mem_bounds {y : Year.Offset} {m : Month.Ordinal} {w : Weekday}
    {n : ℕ} (hn : n ∈ weekdayDatesInMonth y m w) :
    1 ≤ n ∧ n ≤ (m.days y.isLeap).val.toNat := by
  rw [weekdayDatesInMonth_def] at hn
  dsimp only at hn
  rw [List.mem_map] at hn
  rcases hn with ⟨k, hk, rfl⟩
  rw [List.mem_range] at hk
  have hb := firstWeekdayDayNat_bounds y m w
  have h27 : (27 : ℤ) < (m.days y.isLeap).val := Month.Ordinal.days_gt_27 y.isLeap m
  have hd0le : firstWeekdayDayNat y m w ≤ (m.days y.isLeap).val.toNat := by omega
  omega

/-- A valid day `d` of month `m` in year `y` belongs to `weekdayDatesInMonth y m w` if and only if
the date `(y, m, d)` falls on weekday `w`. -/
theorem weekdayDatesInMonth_mem_iff {y : Year.Offset} {m : Month.Ordinal} {w : Weekday}
    {d : Day.Ordinal} (hd : y.Valid m d) :
    d.val.toNat ∈ weekdayDatesInMonth y m w ↔ (PlainDate.mk y m d hd).weekday = w := by
  have hdValid : d.val ≤ (m.days y.isLeap).val := hd
  have hd1 : 1 ≤ d.val := d.property.1
  have hdEq : (d.val.toNat : ℤ) = d.val := Int.toNat_of_nonneg (by omega)
  have hlast : ((m.days y.isLeap).val.toNat : ℤ) = (m.days y.isLeap).val :=
    Int.toNat_of_nonneg (by have := Month.Ordinal.days_gt_27 y.isLeap m; omega)
  rw [weekdayDatesInMonth_def]
  dsimp only
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, heq⟩
    rw [List.mem_range] at hk
    rw [weekday_eq_iff_day_mod_seven]
    dsimp only
    have hdv : (d.val : ZMod 7) = (d.val.toNat : ZMod 7) := by
      rw [← hdEq]; norm_cast
    rw [hdv, ← heq]
    push_cast
    rw [firstWeekdayDayNat_cast]
    have h7z : (7 : ZMod 7) = 0 := by decide
    rw [h7z, zero_mul, add_zero]
  · intro hw
    obtain ⟨hle, k, hk⟩ := firstWeekdayDate_minimal hd hw
    refine ⟨k, ?_, ?_⟩
    · rw [List.mem_range]
      rw [firstWeekdayDate_val] at hk
      omega
    · rw [firstWeekdayDate_val] at hk
      omega

/-- Every element `n` of `weekdayDatesInMonth y m w` corresponds to a valid date `(y, m, d)` with
`d.val.toNat = n` and weekday `w`. -/
theorem mem_weekdayDatesInMonth_iff_exists {y : Year.Offset} {m : Month.Ordinal} {w : Weekday}
    (n : ℕ) :
    n ∈ weekdayDatesInMonth y m w ↔
      ∃ (d : Day.Ordinal) (hd : y.Valid m d),
        d.val.toNat = n ∧ (PlainDate.mk y m d hd).weekday = w := by
  constructor
  · intro hn
    have hb := weekdayDatesInMonth_mem_bounds hn
    have h27 : (m.days y.isLeap).val ≤ 31 := (m.days y.isLeap).property.2
    have hd31 : (n : ℤ) ≤ 31 := by omega
    let d : Day.Ordinal := ⟨(n : ℤ), ⟨by omega, hd31⟩⟩
    have hd : y.Valid m d := by
      change (n : ℤ) ≤ (m.days y.isLeap).val
      have hnonneg : 0 ≤ (m.days y.isLeap).val := by
        have := Month.Ordinal.days_gt_27 y.isLeap m
        omega
      omega
    refine ⟨d, hd, Int.toNat_natCast n, ?_⟩
    exact (weekdayDatesInMonth_mem_iff hd).mp hn
  · rintro ⟨d, hd, rfl, hw⟩
    exact (weekdayDatesInMonth_mem_iff hd).mpr hw

/-! ### Gregorian Scope (Remark 5(b)) -/

/-- Natural-number form of the weekday-date congruence for any Gregorian date from 15 October
1582 onwards (`IsGregorianDate date`). -/
theorem weekday_eq_iff_day_mod_seven_nat {date : PlainDate} (h : IsGregorianDate date)
    (w : Weekday) :
    date.weekday = w ↔
      date.day.val.toNat % 7 = nantomahDateRaw date.year.toInt.toNat date.month w := by
  have hy : 0 ≤ date.year.toInt := le_trans (by decide) (isGregorianDate_year_ge h)
  have hd : 0 ≤ date.day.val := le_trans (by decide) date.day.property.1
  have hdCast : (date.day.val : ZMod 7) = (date.day.val.toNat : ZMod 7) := by
    rw [← Int.toNat_of_nonneg hd]; norm_cast
  rw [weekday_eq_iff_day_mod_seven, ← nantomahDateCode_val_eq_raw hy, hdCast]
  constructor
  · intro heq
    rw [← heq, ZMod.val_natCast]
  · intro heq
    rw [← ZMod.natCast_zmod_val (date.day.val.toNat : ZMod 7), ZMod.val_natCast, heq,
      ZMod.natCast_zmod_val]

/-- For every Gregorian month starting on or after 15 October 1582 (`IsGregorianDate`), the raw
natural-number remainder `nantomahDateRaw` gives the first valid date mod `7`, with `0` standing
for day `7`. -/
theorem firstWeekdayDate_gregorian {y : Year.Offset} {m : Month.Ordinal} (w : Weekday)
    (h : IsGregorianDate ⟨y, m, 1, day_one_valid y m⟩) :
    (firstWeekdayDate y m w).val.toNat % 7 = nantomahDateRaw y.toInt.toNat m w ∧
      (PlainDate.mk y m (firstWeekdayDate y m w) (firstWeekdayDate_valid y m w)).weekday = w := by
  have hy : 0 ≤ y.toInt := by
    have hyge := isGregorianDate_year_ge h
    exact le_trans (by decide) hyge
  refine ⟨?_, firstWeekdayDate_weekday y m w⟩
  rw [firstWeekdayDate_val, Int.toNat_natCast, firstWeekdayDayNat_def,
    nantomahDateCode_val_eq_raw hy]
  dsimp only
  have hlt := nantomahDateRaw_lt_seven y.toInt.toNat m w
  split_ifs with hz
  · rw [hz]
  · exact Nat.mod_eq_of_lt hlt

/-- For every Gregorian month starting on or after 15 October 1582 (`IsGregorianDate`),
`weekdayDatesInMonth y m w` starts at the repaired natural-number remainder `nantomahDateRaw`
(`0 ↦ 7`) and enumerates all dates of weekday `w` in that month. -/
theorem weekdayDatesInMonth_gregorian {y : Year.Offset} {m : Month.Ordinal} (w : Weekday)
    (h : IsGregorianDate ⟨y, m, 1, day_one_valid y m⟩) :
    let r := nantomahDateRaw y.toInt.toNat m w
    let d0 := if r = 0 then 7 else r
    weekdayDatesInMonth y m w =
      (List.range (((m.days y.isLeap).val.toNat - d0) / 7 + 1)).map (fun k ↦ d0 + 7 * k) ∧
      ∀ {d : Day.Ordinal} (hd : y.Valid m d),
        d.val.toNat ∈ weekdayDatesInMonth y m w ↔ (PlainDate.mk y m d hd).weekday = w := by
  have hy : 0 ≤ y.toInt := le_trans (by decide) (isGregorianDate_year_ge h)
  refine ⟨?_, fun hd ↦ weekdayDatesInMonth_mem_iff hd⟩
  rw [weekdayDatesInMonth_def]
  dsimp only
  rw [firstWeekdayDayNat_def, nantomahDateCode_val_eq_raw hy]

/-! ### Worked Examples from Section 4 -/

private theorem weekdayDatesInMonth_compute (y : ℕ) (m : Month.Ordinal) (w : Weekday)
    (r L : ℕ) (hraw : nantomahDateRaw y m w = r) (hpos : r ≠ 0)
    (hdays : (m.days (Year.Offset.ofNat y).isLeap).val.toNat = L) :
    weekdayDatesInMonth (Year.Offset.ofNat y) m w =
      (List.range ((L - r) / 7 + 1)).map (fun k ↦ r + 7 * k) := by
  have hnat : (Year.Offset.ofNat y).toInt.toNat = y := Int.toNat_natCast y
  have hval : (nantomahDateCode (Year.Offset.ofNat y) m w).val = r := by
    rw [nantomahDateCode_val_eq_raw (by change (0 : ℤ) ≤ (y : ℤ); exact Int.natCast_nonneg y),
      hnat, hraw]
  have hd0 : firstWeekdayDayNat (Year.Offset.ofNat y) m w = r := by
    rw [firstWeekdayDayNat_def, hval]
    exact ite_eq_right_iff.mpr (fun hz ↦ absurd hz hpos)
  rw [weekdayDatesInMonth_def]
  dsimp only
  rw [hd0, hdays]

/-- Worked example: Saturdays in December 1998 are `5, 12, 19, 26`. -/
theorem example_1998_12_saturdays :
    nantomahDateRaw 1998 .december .saturday = 5 ∧
      weekdayDatesInMonth (Year.Offset.ofNat 1998) .december .saturday = [5, 12, 19, 26] := by
  have hraw : nantomahDateRaw 1998 .december .saturday = 5 := by
    rw [nantomahDateRaw_def, centuryCodeNat_def, yearCodeNat_def, monthCodeNat_december,
      weekdayCodeNat_saturday]
    decide
  refine ⟨hraw, ?_⟩
  rw [weekdayDatesInMonth_compute 1998 .december .saturday 5 31 hraw (by decide) (by decide)]
  decide

/-- Worked example: Fridays in July 1718 are `1, 8, 15, 22, 29`. -/
theorem example_1718_07_fridays :
    nantomahDateRaw 1718 .july .friday = 1 ∧
      weekdayDatesInMonth (Year.Offset.ofNat 1718) .july .friday = [1, 8, 15, 22, 29] := by
  have hraw : nantomahDateRaw 1718 .july .friday = 1 := by
    rw [nantomahDateRaw_def, centuryCodeNat_def, yearCodeNat_def, monthCodeNat_july,
      weekdayCodeNat_friday]
    decide
  refine ⟨hraw, ?_⟩
  rw [weekdayDatesInMonth_compute 1718 .july .friday 1 31 hraw (by decide) (by decide)]
  decide

/-- Worked example: Wednesdays in January 1972 (leap year) are `5, 12, 19, 26`. -/
theorem example_1972_01_wednesdays :
    nantomahDateRaw 1972 .january .wednesday = 5 ∧
      weekdayDatesInMonth (Year.Offset.ofNat 1972) .january .wednesday = [5, 12, 19, 26] := by
  have hraw : nantomahDateRaw 1972 .january .wednesday = 5 := by
    rw [nantomahDateRaw_def, centuryCodeNat_def, yearCodeNat_def, monthCodeNat_january,
      weekdayCodeNat_wednesday]
    decide
  refine ⟨hraw, ?_⟩
  rw [weekdayDatesInMonth_compute 1972 .january .wednesday 5 31 hraw (by decide) (by decide)]
  decide

/-- Worked example: Sundays in February 2080 (leap year) are `4, 11, 18, 25`, with first-date
remainder `nantomahDateRaw 2080 .february .sunday = 4`. -/
theorem example_2080_02_sundays :
    nantomahDateRaw 2080 .february .sunday = 4 ∧
      weekdayDatesInMonth (Year.Offset.ofNat 2080) .february .sunday = [4, 11, 18, 25] := by
  have hraw : nantomahDateRaw 2080 .february .sunday = 4 := by
    rw [nantomahDateRaw_def, centuryCodeNat_def, yearCodeNat_def, monthCodeNat_february,
      weekdayCodeNat_sunday]
    decide
  refine ⟨hraw, ?_⟩
  rw [weekdayDatesInMonth_compute 2080 .february .sunday 4 29 hraw (by decide) (by decide)]
  decide

end Papers.arxiv_2402_04085
