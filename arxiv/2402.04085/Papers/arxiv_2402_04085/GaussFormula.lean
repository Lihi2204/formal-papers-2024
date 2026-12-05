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
# Gauss' Calendar Formula

This module formalizes Gauss' calendar formula (`Proposition \ref{prop:Gauss-DF}`) from
Section 3 of Kwara Nantomah's note *On Gauss Calendar Formula: An Application of Modular Arithmetic*
(`arXiv:2402.04085v1`), proving its exact agreement with Lean's canonical Gregorian weekday
function `Std.Time.PlainDate.weekday` on all proleptic Gregorian dates and on all Gregorian
dates from 15 October 1582 onwards.

## Main declarations

- `gregorianStart`, `IsGregorianDate`: the Gregorian reform date (15 October 1582) and predicate.
- `gaussWeekdayCode`, `gaussWeekdayCodeNat`, `gaussWeekday`: Gauss' weekday code and weekday
  evaluation, together with the non-leap (`eqn:GDF-1`) and leap January/February (`eqn:GDF-2`)
  expansions.
- `gaussWeekdayCode_eq_weekdayCode`, `gaussWeekday_eq_weekday`: full equivalence between Gauss'
  calendar formula and `Std.Time.PlainDate.weekday` for every `PlainDate`.
- `gaussWeekdayCodeNat_eq_weekdayCodeNat`: natural-number form for Gregorian dates (`≥ 1582-10-15`).
- `weekdayCode_sub_january_first`, `weekdayCode_sub_january_first_nonleap`,
  `weekdayCode_first_of_month_leap`: 1st-of-month weekday interpretations.
- `example_1911_12_25`, `example_1693_05_13`, `example_1743_01_18`, `example_2004_02_23`,
  `example_2048_01_29`: all five worked examples from Section 3.

## Source correspondence

- Proposition (`prop:Gauss-DF`, `eqn:GDF-1`, `eqn:GDF-2`, `main.tex:129-138`):
  `gaussWeekdayCode`, `gaussWeekdayCode_eq_unadjusted`, `gaussWeekdayCode_eq_leapJanFeb`,
  `gaussWeekdayCode_eq_weekdayCode`, `gaussWeekday_eq_weekday`.
- Remark (`main.tex:317-325`): `weekdayCode_sub_january_first_nonleap`,
  `weekdayCode_sub_january_first`, `weekdayCode_first_of_month_leap`.
- Examples (`main.tex:355-431`): `example_1911_12_25` through `example_2048_01_29`.
- Concluding Remark (b) (`main.tex:535`): `gregorianStart`, `IsGregorianDate`,
  `gaussWeekdayCodeNat_eq_weekdayCodeNat`.

## Formalization Notes

None in Section 3.
-/

public section

namespace Papers.arxiv_2402_04085

open Std.Time

/-! ### Gregorian Date Range -/

/-- Start date of the Gregorian calendar reform: 15 October 1582. -/
def gregorianStart : PlainDate :=
  ⟨1582, 10, 15, by decide⟩

theorem gregorianStart_def : gregorianStart = ⟨1582, 10, 15, by decide⟩ := by
  rw [gregorianStart]

/-- Predicate holding when `date` is on or after 15 October 1582 in the Gregorian calendar. -/
def IsGregorianDate (date : PlainDate) : Prop :=
  compare gregorianStart date ≠ .gt

theorem isGregorianDate_def (date : PlainDate) :
    IsGregorianDate date = (compare gregorianStart date ≠ .gt) := by
  rw [IsGregorianDate]

/-- Lexicographic characterization of `IsGregorianDate` in terms of year, month, and day. -/
@[simp] theorem isGregorianDate_iff (date : PlainDate) :
    IsGregorianDate date ↔
      (1582 < date.year.toInt ∨
        (date.year.toInt = 1582 ∧
          (10 < date.month.val ∨ (date.month.val = 10 ∧ 15 ≤ date.day.val)))) := by
  rw [isGregorianDate_def, PlainDate.compare_def, gregorianStart_def]
  simp only [compareLex, compareOn]
  change ((compare (1582 : ℤ) date.year.toInt).then
    ((compare (10 : ℤ) date.month.val).then (compare (15 : ℤ) date.day.val))) ≠ .gt ↔ _
  simp only [compare, compareOfLessAndEq, Ordering.then]
  split_ifs <;> simp_all <;> omega

/-- Every Gregorian date (`≥ 1582-10-15`) has year `≥ 1582`. -/
theorem isGregorianDate_year_ge {date : PlainDate} (h : IsGregorianDate date) :
    1582 ≤ date.year.toInt := by
  rw [isGregorianDate_iff] at h
  omega

/-- 15 October 1582 is a Gregorian date, while 14 October 1582 is not. -/
theorem gregorianStart_boundary :
    IsGregorianDate ⟨1582, 10, 15, by decide⟩ ∧ ¬ IsGregorianDate ⟨1582, 10, 14, by decide⟩ := by
  rw [isGregorianDate_def, isGregorianDate_def, gregorianStart_def]
  decide

/-! ### Gauss' Formula Definition -/

/-- Gauss' modular weekday code in `ZMod 7` for any `PlainDate`, splitting `year` into century
`year.ediv 100` and two-digit year `(year.emod 100).toNat` and reducing January/February by `1`
in leap years. -/
def gaussWeekdayCode (date : PlainDate) : ZMod 7 :=
  let c : ℤ := date.year.toInt.ediv 100
  let y₂ : ℕ := (date.year.toInt.emod 100).toNat
  (date.day.val : ZMod 7) + effectiveMonthCode date.year.isLeap date.month +
    centuryCode c + yearCode y₂

theorem gaussWeekdayCode_def (date : PlainDate) :
    gaussWeekdayCode date =
      (date.day.val : ZMod 7) + effectiveMonthCode date.year.isLeap date.month +
        centuryCode (date.year.toInt.ediv 100) +
        yearCode (date.year.toInt.emod 100).toNat := by
  rw [gaussWeekdayCode]

/-- Unadjusted Gauss formula `W = (D + M + C + Y) mod 7` outside leap-year January/February. -/
theorem gaussWeekdayCode_eq_unadjusted {date : PlainDate}
    (h : ¬ (date.year.isLeap = true ∧ (date.month = .january ∨ date.month = .february))) :
    gaussWeekdayCode date =
      (date.day.val : ZMod 7) + monthCode date.month +
        centuryCode (date.year.toInt.ediv 100) +
        yearCode (date.year.toInt.emod 100).toNat := by
  rw [gaussWeekdayCode_def, effectiveMonthCode_def]
  split_ifs
  rfl

/-- Leap-year January/February Gauss formula `W = [(D + M + C + Y) - 1] mod 7`. -/
theorem gaussWeekdayCode_eq_leapJanFeb {date : PlainDate}
    (h : date.year.isLeap = true ∧ (date.month = .january ∨ date.month = .february)) :
    gaussWeekdayCode date =
      (date.day.val : ZMod 7) + monthCode date.month +
        centuryCode (date.year.toInt.ediv 100) +
        yearCode (date.year.toInt.emod 100).toNat - 1 := by
  rw [gaussWeekdayCode_def, effectiveMonthCode_def]
  split_ifs
  ring

/-- Natural-number Gauss weekday code in `{0, ..., 6}` subtracting `1` before reduction modulo `7`
in January and February of leap years. -/
def gaussWeekdayCodeNat (y : ℕ) (m : Month.Ordinal) (d : Day.Ordinal) : ℕ :=
  let base := d.val.toNat + monthCodeNat m + centuryCodeNat (y / 100) + yearCodeNat (y % 100)
  if (Year.Offset.ofNat y).isLeap = true ∧ (m = .january ∨ m = .february) then
    (base - 1) % 7
  else
    base % 7

theorem gaussWeekdayCodeNat_def (y : ℕ) (m : Month.Ordinal) (d : Day.Ordinal) :
    gaussWeekdayCodeNat y m d =
      let base := d.val.toNat + monthCodeNat m + centuryCodeNat (y / 100) + yearCodeNat (y % 100)
      if (Year.Offset.ofNat y).isLeap = true ∧ (m = .january ∨ m = .february) then
        (base - 1) % 7
      else
        base % 7 := by
  rw [gaussWeekdayCodeNat]

/-- Agreement between `(gaussWeekdayCode date).val` and `gaussWeekdayCodeNat` for all nonnegative
years `0 ≤ date.year.toInt`. -/
theorem gaussWeekdayCode_val_eq_nat (date : PlainDate) (hy : 0 ≤ date.year.toInt) :
    (gaussWeekdayCode date).val =
      gaussWeekdayCodeNat date.year.toInt.toNat date.month date.day := by
  have hyEq : (date.year.toInt.toNat : ℤ) = date.year.toInt := Int.toNat_of_nonneg hy
  have hofNat : Year.Offset.ofNat date.year.toInt.toNat = date.year := by
    change (date.year.toInt.toNat : ℤ) = date.year.toInt
    exact hyEq
  have hd : 1 ≤ date.day.val := date.day.property.1
  have hdEq : (date.day.val.toNat : ℤ) = date.day.val := Int.toNat_of_nonneg (by omega)
  have hcEq : date.year.toInt.ediv 100 = (date.year.toInt.toNat / 100 : ℕ) := by
    change date.year.toInt / 100 = _
    rw [← hyEq, Int.natCast_ediv]
    rfl
  have hmEq : (date.year.toInt.emod 100).toNat = date.year.toInt.toNat % 100 := by
    change (date.year.toInt % 100).toNat = _
    rw [← hyEq]
    omega
  have hcast :
      (gaussWeekdayCodeNat date.year.toInt.toNat date.month date.day : ZMod 7) =
        gaussWeekdayCode date := by
    rw [gaussWeekdayCodeNat_def, gaussWeekdayCode_def, effectiveMonthCode_def, hofNat, hcEq, hmEq,
      centuryCode_natCast, yearCode_eq_yearCodeNat, monthCode_def]
    dsimp only
    have hdZ : (date.day.val : ZMod 7) = (date.day.val.toNat : ZMod 7) := by
      rw [← hdEq]
      norm_cast
    rw [hdZ]
    split_ifs with hleap
    · have hbase : 1 ≤ date.day.val.toNat + monthCodeNat date.month +
          centuryCodeNat (date.year.toInt.toNat / 100) +
          yearCodeNat (date.year.toInt.toNat % 100) := by omega
      rw [ZMod.natCast_mod, Nat.cast_sub hbase]
      push_cast
      ring
    · rw [ZMod.natCast_mod]
      push_cast
      ring
  have hlt : gaussWeekdayCodeNat date.year.toInt.toNat date.month date.day < 7 := by
    rw [gaussWeekdayCodeNat_def]
    dsimp only
    split_ifs <;> exact Nat.mod_lt _ (by decide)
  rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- Weekday predicted by Gauss' calendar formula. -/
def gaussWeekday (date : PlainDate) : Weekday :=
  weekdayOfZMod (gaussWeekdayCode date)

theorem gaussWeekday_def (date : PlainDate) :
    gaussWeekday date = weekdayOfZMod (gaussWeekdayCode date) := by
  rw [gaussWeekday]

/-! ### Proof of Gauss' Formula vs. `Std.Time.PlainDate.weekday` -/

private theorem zmod_emod_seven (a : ℤ) : ((a % 7 : ℤ) : ZMod 7) = (a : ZMod 7) := by
  have hd : a = 7 * (a / 7) + a % 7 := by omega
  have hc := congrArg (Int.cast (R := ZMod 7)) hd
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] at hc
  have h7 : (7 : ZMod 7) = 0 := by decide
  rw [h7, zero_mul, zero_add] at hc
  exact hc.symm

private theorem weekdayCode_ofOrdinal_ofNatWrapping (r : ℤ) :
    weekdayCode (Weekday.ofOrdinal (Internal.Bounded.LE.ofNatWrapping r (by decide))) =
      ((r + 1 : ℤ) : ZMod 7) := by
  let o : Weekday.Ordinal := Internal.Bounded.LE.ofNatWrapping r (by decide)
  have ho : o.val = (r - 1) % 7 + 1 := by
    simp only [o, Internal.Bounded.LE.ofNatWrapping]
    have h1 : 0 ≤ (r - 1) % (7 - 1 + 1) := Int.emod_nonneg (r - 1) (by decide)
    have h2 : (r - 1) % (7 - 1 + 1) < 7 - 1 + 1 := Int.emod_lt_of_pos (r - 1) (by decide)
    omega
  have hord :
      ∀ o : Weekday.Ordinal,
        weekdayCode (Weekday.ofOrdinal o) = ((o.val + 1 : ℤ) : ZMod 7) := by
    intro o'
    have hv : o'.val = 1 ∨ o'.val = 2 ∨ o'.val = 3 ∨ o'.val = 4 ∨
        o'.val = 5 ∨ o'.val = 6 ∨ o'.val = 7 := by
      have h1 : 1 ≤ o'.val := o'.property.1
      have h2 : o'.val ≤ 7 := o'.property.2
      omega
    rcases hv with h | h | h | h | h | h | h
    · have hoeq : o' = Weekday.toOrdinal .monday := Subtype.ext h
      rw [hoeq, show Weekday.ofOrdinal (Weekday.toOrdinal .monday) = .monday by decide,
        weekdayCode_monday, show (Weekday.toOrdinal .monday).val = 1 by decide]
      decide
    · have hoeq : o' = Weekday.toOrdinal .tuesday := Subtype.ext h
      rw [hoeq, show Weekday.ofOrdinal (Weekday.toOrdinal .tuesday) = .tuesday by decide,
        weekdayCode_tuesday, show (Weekday.toOrdinal .tuesday).val = 2 by decide]
      decide
    · have hoeq : o' = Weekday.toOrdinal .wednesday := Subtype.ext h
      rw [hoeq, show Weekday.ofOrdinal (Weekday.toOrdinal .wednesday) = .wednesday by decide,
        weekdayCode_wednesday, show (Weekday.toOrdinal .wednesday).val = 3 by decide]
      decide
    · have hoeq : o' = Weekday.toOrdinal .thursday := Subtype.ext h
      rw [hoeq, show Weekday.ofOrdinal (Weekday.toOrdinal .thursday) = .thursday by decide,
        weekdayCode_thursday, show (Weekday.toOrdinal .thursday).val = 4 by decide]
      decide
    · have hoeq : o' = Weekday.toOrdinal .friday := Subtype.ext h
      rw [hoeq, show Weekday.ofOrdinal (Weekday.toOrdinal .friday) = .friday by decide,
        weekdayCode_friday, show (Weekday.toOrdinal .friday).val = 5 by decide]
      decide
    · have hoeq : o' = Weekday.toOrdinal .saturday := Subtype.ext h
      rw [hoeq, show Weekday.ofOrdinal (Weekday.toOrdinal .saturday) = .saturday by decide,
        weekdayCode_saturday, show (Weekday.toOrdinal .saturday).val = 6 by decide]
      decide
    · have hoeq : o' = Weekday.toOrdinal .sunday := Subtype.ext h
      rw [hoeq, show Weekday.ofOrdinal (Weekday.toOrdinal .sunday) = .sunday by decide,
        weekdayCode_sunday, show (Weekday.toOrdinal .sunday).val = 7 by decide]
      decide
  change weekdayCode (Weekday.ofOrdinal o) = _
  rw [hord o, ho]
  simp only [Int.cast_add, Int.cast_one]
  rw [zmod_emod_seven]
  push_cast
  ring

private theorem weekdayCode_plainDate_weekday (date : PlainDate) :
    weekdayCode date.weekday = ((date.toEpochDay.val + 5 : ℤ) : ZMod 7) := by
  rw [PlainDate.weekday]
  simp only [weekdayCode_ofOrdinal_ofNatWrapping]
  split_ifs with h
  · simp only [Int.cast_add, Int.cast_one]
    rw [zmod_emod_seven]
    push_cast
    ring
  · simp only [Int.cast_add, Int.cast_ofNat, Int.cast_one]
    rw [zmod_emod_seven]
    push_cast
    have h61 : (6 : ZMod 7) + 1 = 0 := by decide
    calc ((date.toEpochDay.val : ZMod 7) + 5) + 6 + 1
        = (date.toEpochDay.val : ZMod 7) + 5 + ((6 : ZMod 7) + 1) := by ring
      _ = (date.toEpochDay.val : ZMod 7) + 5 := by rw [h61, add_zero]

private theorem era_tdiv_eq_ediv (y : ℤ) :
    (if y ≥ 0 then y else y - 399).tdiv 400 = y / 400 := by
  split_ifs with hy
  · exact Int.tdiv_eq_ediv_of_nonneg hy
  · rw [Int.tdiv_eq_ediv]
    have hq : 400 * (y / 400) + y % 400 = y := Int.mul_ediv_add_emod y 400
    have hr1 : 0 ≤ y % 400 := Int.emod_nonneg y (by decide)
    have hr2 : y % 400 < 400 := Int.emod_lt_of_pos y (by decide)
    split_ifs with hor
    · rcases hor with hpos | hdvd
      · omega
      · have hrm : y % 400 = 399 := by
          rcases hdvd with ⟨k, hk⟩
          omega
        have hrewrite : y - 399 = 400 * (y / 400) := by omega
        rw [hrewrite, Int.mul_ediv_cancel_left _ (by decide), Int.add_zero]
    · have hsign : Int.sign (400 : ℤ) = 1 := by decide
      have hdvd : ¬ (400 : ℤ) ∣ y - 399 := fun h => hor (Or.inr h)
      have hrne : y % 400 ≠ 399 := by
        intro heq
        apply hdvd
        exact ⟨y / 400, by omega⟩
      have hrewrite : y - 399 = 400 * (y / 400 - 1) + (y % 400 + 1) := by omega
      have hpos1 : 0 ≤ y % 400 + 1 := by omega
      have hlt1 : y % 400 + 1 < 400 := by omega
      have hed : (y - 399) / 400 = y / 400 - 1 := by
        rw [hrewrite, Int.mul_add_ediv_left _ _ (by decide), Int.ediv_eq_zero_of_lt hpos1 hlt1,
          Int.add_zero]
      rw [hed, hsign]
      omega

private theorem zmod7_century_step (r : ZMod 7) :
    124 * r + 7 = 2 * (3 - r) + 1 := by
  have h7 : (7 : ZMod 7) = 0 := by decide
  have h126 : (126 : ZMod 7) = 0 := by decide
  calc 124 * r + 7
      = 2 * (3 - r) + 1 + 126 * r := by ring
    _ = 2 * (3 - r) + 1 + 0 * r := by rw [h126]
    _ = 2 * (3 - r) + 1 := by ring

private theorem month_toInt_march_dec (m : Month.Ordinal) (hm : m.toInt > 2) :
    (((153 * (m.toInt + (if m.toInt > 2 then -3 else 9)) + 2) / 5 - 1 - 3 : ℤ) : ZMod 7) =
      monthCode m := by
  rw [ite_eq_left_iff.mpr (fun h => absurd hm h)]
  induction m using monthOrdinal_cases
  · exfalso; exact absurd hm (by decide)
  · exfalso; exact absurd hm (by decide)
  · rw [monthCode_march]; decide
  · rw [monthCode_april]; decide
  · rw [monthCode_may]; decide
  · rw [monthCode_june]; decide
  · rw [monthCode_july]; decide
  · rw [monthCode_august]; decide
  · rw [monthCode_september]; decide
  · rw [monthCode_october]; decide
  · rw [monthCode_november]; decide
  · rw [monthCode_december]; decide

private theorem month_toInt_jan_feb_sub4 (m : Month.Ordinal)
    (hm : m = .january ∨ m = .february) :
    (((153 * (m.toInt + 9) + 2) / 5 - 1 - 4 : ℤ) : ZMod 7) = monthCode m := by
  rcases hm with rfl | rfl
  · rw [monthCode_january]; decide
  · rw [monthCode_february]; decide

private theorem month_toInt_jan_feb_sub5 (m : Month.Ordinal)
    (hm : m = .january ∨ m = .february) :
    (((153 * (m.toInt + 9) + 2) / 5 - 1 - 5 : ℤ) : ZMod 7) = monthCode m - 1 := by
  rcases hm with rfl | rfl
  · rw [monthCode_january]; decide
  · rw [monthCode_february]; decide

private theorem toEpochDay_add_five_mod_seven (date : PlainDate) :
    ((date.toEpochDay.val + 5 : ℤ) : ZMod 7) = gaussWeekdayCode date := by
  let y : ℤ := date.year.toInt
  let c : ℤ := y / 100
  let y₂ : ℤ := y % 100
  have hyDecomp : y = 100 * c + y₂ := (Int.mul_ediv_add_emod y 100).symm
  have hy2_lo : 0 ≤ y₂ := Int.emod_nonneg y (by decide)
  have hy2_hi : y₂ < 100 := Int.emod_lt_of_pos y (by decide)
  let c4 : ℤ := c % 4
  have hc4_lo : 0 ≤ c4 := Int.emod_nonneg c (by decide)
  have hc4_hi : c4 < 4 := Int.emod_lt_of_pos c (by decide)
  have hcDecomp : c = 4 * (c / 4) + c4 := (Int.mul_ediv_add_emod c 4).symm
  have hcenturyC : centuryCode c = ((2 * (3 - c4) + 1 : ℤ) : ZMod 7) := by
    rw [centuryCode_def]
  have hy2Nat : (y₂.toNat : ℤ) = y₂ := Int.toNat_of_nonneg hy2_lo
  have hyearY2 : yearCode y₂.toNat = ((y₂ + y₂ / 4 : ℤ) : ZMod 7) := by
    rw [yearCode_def]
    have hdiv : ((y₂.toNat / 4 : ℕ) : ℤ) = y₂ / 4 := by
      rw [Int.natCast_ediv, hy2Nat]
      norm_cast
    rw [← Int.cast_natCast (y₂.toNat + y₂.toNat / 4), Int.natCast_add, hy2Nat, hdiv]
  have h7z : (7 : ZMod 7) = 0 := by decide
  rw [gaussWeekdayCode_def]
  change _ = (date.day.val : ZMod 7) + effectiveMonthCode date.year.isLeap date.month +
    centuryCode c + yearCode y₂.toNat
  rw [hcenturyC, hyearY2]
  rw [PlainDate.toEpochDay]
  change ((
    let yAdj : ℤ := if date.month.toInt > 2 then date.year else date.year.toInt - 1
    let era : ℤ := (if yAdj ≥ 0 then yAdj else yAdj - 399).tdiv 400
    let yoe : ℤ := yAdj - era * 400
    let m : ℤ := date.month.toInt
    let d : ℤ := date.day.toInt
    let doy : ℤ := (153 * (m + (if m > 2 then -3 else 9)) + 2).tdiv 5 + d - 1
    let doe : ℤ := yoe * 365 + yoe.tdiv 4 - yoe.tdiv 100 + doy
    era * 146097 + doe - 719468 + 5 : ℤ) : ZMod 7) = _
  dsimp only
  have hera : ∀ yAdj : ℤ,
      (if yAdj ≥ 0 then yAdj else yAdj - 399).tdiv 400 = yAdj / 400 := era_tdiv_eq_ediv
  rw [hera]
  set yAdj : ℤ := if date.month.toInt > 2 then date.year else date.year.toInt - 1
  set era : ℤ := yAdj / 400
  set yoe : ℤ := yAdj - era * 400
  have hyoe_eq : yoe = yAdj % 400 := by
    have h := Int.mul_ediv_add_emod yAdj 400
    omega
  have hyoe_nonneg : 0 ≤ yoe := by rw [hyoe_eq]; exact Int.emod_nonneg yAdj (by decide)
  have hm_pos : 1 ≤ date.month.toInt := date.month.property.1
  have hm_le : date.month.toInt ≤ 12 := date.month.property.2
  have hdoy_nonneg :
      0 ≤ 153 * (date.month.toInt + (if date.month.toInt > 2 then -3 else 9)) + 2 := by
    split_ifs <;> omega
  rw [Int.tdiv_eq_ediv_of_nonneg hyoe_nonneg (b := 4),
    Int.tdiv_eq_ediv_of_nonneg hyoe_nonneg (b := 100),
    Int.tdiv_eq_ediv_of_nonneg hdoy_nonneg (b := 5)]
  have hera0 : ((era * 146097 : ℤ) : ZMod 7) = 0 := by
    have h146097 : (146097 : ℤ) = 7 * 20871 := by decide
    rw [h146097]
    simp only [Int.cast_mul, Int.cast_ofNat]
    rw [h7z]
    ring
  have hconst : ((-719468 : ℤ) : ZMod 7) + ((5 : ℤ) : ZMod 7) = 4 := by decide
  have hy365 : ((yoe * 365 : ℤ) : ZMod 7) = (yoe : ZMod 7) := by
    have h365 : (365 : ℤ) = 7 * 52 + 1 := by decide
    rw [h365]
    simp only [Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_one]
    rw [h7z]
    ring
  have hcastMain :
      ((era * 146097 + (yoe * 365 + yoe / 4 - yoe / 100 +
        ((153 * (date.month.toInt + (if date.month.toInt > 2 then -3 else 9)) + 2) / 5 +
          date.day.toInt - 1)) - 719468 + 5 : ℤ) : ZMod 7) =
      (date.day.val : ZMod 7) + ((yoe + yoe / 4 - yoe / 100 + 4 +
        ((153 * (date.month.toInt + (if date.month.toInt > 2 then -3 else 9)) + 2) / 5 - 1) :
          ℤ) : ZMod 7) := by
    have hsplit : era * 146097 + (yoe * 365 + yoe / 4 - yoe / 100 +
        ((153 * (date.month.toInt + (if date.month.toInt > 2 then -3 else 9)) + 2) / 5 +
          date.day.toInt - 1)) - 719468 + 5 =
        era * 146097 + yoe * 365 + date.day.toInt +
        (yoe / 4 - yoe / 100 +
          ((153 * (date.month.toInt + (if date.month.toInt > 2 then -3 else 9)) + 2) / 5 - 1)) +
        (-719468 + 5) := by ring
    change ((era * 146097 + (yoe * 365 + yoe / 4 - yoe / 100 +
        ((153 * (date.month.toInt + (if date.month.toInt > 2 then -3 else 9)) + 2) / 5 +
          date.day.toInt - 1)) - 719468 + 5 : ℤ) : ZMod 7) = _
    rw [hsplit]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_one]
    have hdval : date.day.toInt = date.day.val := rfl
    rw [hdval, hera0, hy365, hconst]
    ring
  change ((era * 146097 + (yoe * 365 + yoe / 4 - yoe / 100 +
      ((153 * (date.month.toInt + (if date.month.toInt > 2 then -3 else 9)) + 2) / 5 +
        date.day.toInt - 1)) - 719468 + 5 : ℤ) : ZMod 7) = _
  rw [hcastMain]
  clear hcastMain hera0 hconst hy365
  by_cases hm2 : date.month.toInt > 2
  · have hyAdj_eq : yAdj = y := by simp [yAdj, hm2, y]; rfl
    have hyoe_form : yoe = 100 * c4 + y₂ := by
      rw [hyoe_eq, hyAdj_eq]
      have h400 : y = 400 * (c / 4) + (100 * c4 + y₂) := by omega
      rw [h400, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    have hyoe4 : yoe / 4 = 25 * c4 + y₂ / 4 := by rw [hyoe_form]; omega
    have hyoe100 : yoe / 100 = c4 := by rw [hyoe_form]; omega
    have hm1 : date.month ≠ .january := by
      intro h; rw [h] at hm2; exact absurd hm2 (by decide)
    have hm2' : date.month ≠ .february := by
      intro h; rw [h] at hm2; exact absurd hm2 (by decide)
    rw [effectiveMonthCode_of_not_jan_feb _ hm1 hm2']
    have hmonthTerm := month_toInt_march_dec date.month hm2
    have hsplit : yoe + yoe / 4 - yoe / 100 + 4 +
        ((153 * (date.month.toInt + (if date.month.toInt > 2 then -3 else 9)) + 2) / 5 - 1) =
        (124 * c4 + 7) + (y₂ + y₂ / 4) +
        ((153 * (date.month.toInt + (if date.month.toInt > 2 then -3 else 9)) + 2) / 5 -
          1 - 3) := by
      rw [hyoe4, hyoe100, hyoe_form]; ring
    rw [hsplit]
    push_cast
    rw [zmod7_century_step (c4 : ZMod 7), ← hmonthTerm]
    push_cast
    ring
  · have hyAdj_eq : yAdj = y - 1 := by
      have hto :
          yAdj = if date.month.toInt > 2 then date.year.toInt else date.year.toInt - 1 := rfl
      rw [hto, ite_eq_right_iff.mpr (fun h => absurd h hm2)]
    have hm12 : date.month = .january ∨ date.month = .february := by
      have hord : date.month.val = date.month.toInt := rfl
      have hm12val : date.month.val = 1 ∨ date.month.val = 2 := by omega
      rcases hm12val with hv | hv
      · left; exact Subtype.ext hv
      · right; exact Subtype.ext hv
    rw [ite_eq_right_iff.mpr (fun h => absurd h hm2)]
    have hleap_iff : date.year.isLeap = true ↔ 4 ∣ y ∧ (¬ 100 ∣ y ∨ 400 ∣ y) := by
      have hof : date.year = Year.Offset.ofInt y := rfl
      rw [hof, isLeapYear_iff]
    by_cases hy2_zero : y₂ = 0
    · have hy0 : y = 100 * c := by omega
      have hyear0 : ((y₂ + y₂ / 4 : ℤ) : ZMod 7) = 0 := by rw [hy2_zero]; decide
      have h100dvd : (100 : ℤ) ∣ y := ⟨c, hy0⟩
      have h4dvd : (4 : ℤ) ∣ y := ⟨25 * c, by omega⟩
      have h400dvd : (400 : ℤ) ∣ y ↔ c4 = 0 := by
        constructor
        · intro ⟨k, hk⟩
          have : c = 4 * k := by omega
          omega
        · intro hc0
          exact ⟨c / 4, by omega⟩
      by_cases hc4_zero : c4 = 0
      · have hleap : date.year.isLeap = true :=
          hleap_iff.mpr ⟨h4dvd, Or.inr (h400dvd.mpr hc4_zero)⟩
        have hyoe_399 : yoe = 399 := by
          rw [hyoe_eq, hyAdj_eq]
          have h400 : y - 1 = 400 * (c / 4 - 1) + 399 := by omega
          rw [h400, Int.mul_add_emod_self_left]
          decide
        have hyoe_val : yoe + yoe / 4 - yoe / 100 = 495 := by rw [hyoe_399]; decide
        have hcent0 : ((2 * (3 - c4) + 1 : ℤ) : ZMod 7) = 0 := by rw [hc4_zero]; decide
        have hsplit : yoe + yoe / 4 - yoe / 100 + 4 +
            ((153 * (date.month.toInt + 9) + 2) / 5 - 1) =
            504 + ((153 * (date.month.toInt + 9) + 2) / 5 - 1 - 5) := by
          rw [hyoe_val]; ring
        have h504 : ((504 : ℤ) : ZMod 7) = 0 := by decide
        have hmonthJ := month_toInt_jan_feb_sub5 date.month hm12
        rw [hyear0, hcent0, hsplit, effectiveMonthCode_def,
          ite_eq_left_iff.mpr (fun hn => absurd ⟨hleap, hm12⟩ hn),
          Int.cast_add, h504, hmonthJ]
        ring
      · have hnotleap :
            ¬ (date.year.isLeap = true ∧ (date.month = .january ∨ date.month = .february)) := by
          intro ⟨hl, _⟩
          rcases (hleap_iff.mp hl).2 with hn100 | h400
          · exact hn100 h100dvd
          · exact hc4_zero (h400dvd.mp h400)
        have hyoe_form : yoe = 100 * (c4 - 1) + 99 := by
          rw [hyoe_eq, hyAdj_eq]
          have h400 : y - 1 = 400 * (c / 4) + (100 * (c4 - 1) + 99) := by omega
          rw [h400, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        have hyoe4 : yoe / 4 = 25 * (c4 - 1) + 24 := by rw [hyoe_form]; omega
        have hyoe100 : yoe / 100 = c4 - 1 := by rw [hyoe_form]; omega
        have hsplit : yoe + yoe / 4 - yoe / 100 + 4 +
            ((153 * (date.month.toInt + 9) + 2) / 5 - 1) =
            (124 * c4 + 7) + ((153 * (date.month.toInt + 9) + 2) / 5 - 1 - 4) := by
          rw [hyoe4, hyoe100, hyoe_form]; ring
        have hmonthJ := month_toInt_jan_feb_sub4 date.month hm12
        rw [hyear0, hsplit, effectiveMonthCode_def,
          ite_eq_right_iff.mpr (fun hn => absurd hn hnotleap),
          Int.cast_add, hmonthJ]
        push_cast
        rw [zmod7_century_step (c4 : ZMod 7)]
        ring
    · have hy2_pos : 1 ≤ y₂ := by omega
      have hyoe_form : yoe = 100 * c4 + (y₂ - 1) := by
        rw [hyoe_eq, hyAdj_eq]
        have h400 : y - 1 = 400 * (c / 4) + (100 * c4 + (y₂ - 1)) := by omega
        rw [h400, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      have hyoe4 : yoe / 4 = 25 * c4 + (y₂ - 1) / 4 := by rw [hyoe_form]; omega
      have hyoe100 : yoe / 100 = c4 := by rw [hyoe_form]; omega
      have hnot100 : ¬ (100 : ℤ) ∣ y := by
        intro ⟨k, hk⟩
        have : y₂ = 0 := by omega
        exact hy2_zero this
      have h4dvd_iff : (4 : ℤ) ∣ y ↔ (4 : ℤ) ∣ y₂ := by
        constructor <;> intro ⟨k, hk⟩
        · exact ⟨k - 25 * c, by omega⟩
        · exact ⟨25 * c + k, by omega⟩
      by_cases h4y2 : (4 : ℤ) ∣ y₂
      · have hleap : date.year.isLeap = true :=
          hleap_iff.mpr ⟨h4dvd_iff.mpr h4y2, Or.inl hnot100⟩
        have hdiv4 : (y₂ - 1) / 4 = y₂ / 4 - 1 := by
          rcases h4y2 with ⟨k, hk⟩
          omega
        have hsplit : yoe + yoe / 4 - yoe / 100 + 4 +
            ((153 * (date.month.toInt + 9) + 2) / 5 - 1) =
            (124 * c4 + 7) + (y₂ + y₂ / 4) +
            ((153 * (date.month.toInt + 9) + 2) / 5 - 1 - 5) := by
          rw [hyoe4, hyoe100, hyoe_form, hdiv4]; ring
        have hmonthJ := month_toInt_jan_feb_sub5 date.month hm12
        rw [hsplit, effectiveMonthCode_def,
          ite_eq_left_iff.mpr (fun hn => absurd ⟨hleap, hm12⟩ hn),
          Int.cast_add, Int.cast_add, hmonthJ]
        push_cast
        rw [zmod7_century_step (c4 : ZMod 7)]
        ring
      · have hnotleap :
            ¬ (date.year.isLeap = true ∧ (date.month = .january ∨ date.month = .february)) := by
          intro ⟨hl, _⟩
          exact h4y2 (h4dvd_iff.mp (hleap_iff.mp hl).1)
        have hdiv4 : (y₂ - 1) / 4 = y₂ / 4 := by
          have hrem : y₂ % 4 ≠ 0 := fun h => h4y2 (Int.dvd_iff_emod_eq_zero.mpr h)
          omega
        have hsplit : yoe + yoe / 4 - yoe / 100 + 4 +
            ((153 * (date.month.toInt + 9) + 2) / 5 - 1) =
            (124 * c4 + 7) + (y₂ + y₂ / 4) +
            ((153 * (date.month.toInt + 9) + 2) / 5 - 1 - 4) := by
          rw [hyoe4, hyoe100, hyoe_form, hdiv4]; ring
        have hmonthJ := month_toInt_jan_feb_sub4 date.month hm12
        rw [hsplit, effectiveMonthCode_def,
          ite_eq_right_iff.mpr (fun hn => absurd hn hnotleap),
          Int.cast_add, Int.cast_add, hmonthJ]
        push_cast
        rw [zmod7_century_step (c4 : ZMod 7)]
        ring

/-- Gauss' modular calendar formula agrees with `Std.Time.PlainDate.weekday` for every
proleptic Gregorian date `date : PlainDate`. -/
theorem gaussWeekdayCode_eq_weekdayCode (date : PlainDate) :
    gaussWeekdayCode date = weekdayCode date.weekday := by
  rw [weekdayCode_plainDate_weekday, toEpochDay_add_five_mod_seven]

/-- Weekday form of Gauss' calendar formula for every `date : PlainDate`. -/
theorem gaussWeekday_eq_weekday (date : PlainDate) :
    gaussWeekday date = date.weekday := by
  rw [gaussWeekday_def, gaussWeekdayCode_eq_weekdayCode, weekdayOfZMod_weekdayCode]

/-- Natural-number form of Gauss' calendar formula for Gregorian dates from 15 October 1582
onwards (`IsGregorianDate date`). -/
theorem gaussWeekdayCodeNat_eq_weekdayCodeNat {date : PlainDate} (h : IsGregorianDate date) :
    gaussWeekdayCodeNat date.year.toInt.toNat date.month date.day =
      weekdayCodeNat date.weekday := by
  have hy : 0 ≤ date.year.toInt := by
    have := isGregorianDate_year_ge h
    omega
  rw [← gaussWeekdayCode_val_eq_nat date hy, gaussWeekdayCode_eq_weekdayCode, weekdayCode_val]

/-! ### Month-Code Interpretation (Weekday Difference from January 1) -/

/-- Day 1 is valid in every month of every year. -/
theorem day_one_valid (y : Year.Offset) (m : Month.Ordinal) : y.Valid m 1 := by
  change (1 : Day.Ordinal).val ≤ (m.days y.isLeap).val
  have hgt : (27 : ℤ) < (m.days y.isLeap).val := Month.Ordinal.days_gt_27 y.isLeap m
  have h1 : (1 : Day.Ordinal).val = 1 := by decide
  rw [h1]
  omega

/-- For any year `y` and month `m`, the weekday shift in `ZMod 7` from 1 January to 1 `m` equals
the cumulative number of days in previous months modulo `7`. -/
theorem weekdayCode_sub_january_first (y : Year.Offset) (m : Month.Ordinal) :
    weekdayCode (PlainDate.mk y m 1 (day_one_valid y m)).weekday -
      weekdayCode (PlainDate.mk y 1 1 (day_one_valid y 1)).weekday =
      ((Month.Ordinal.cumulativeDays y.isLeap m).val : ZMod 7) := by
  rw [← gaussWeekdayCode_eq_weekdayCode, ← gaussWeekdayCode_eq_weekdayCode]
  rw [gaussWeekdayCode_def, gaussWeekdayCode_def]
  have h1m : (1 : Month.Ordinal) = .january := by decide
  dsimp only
  rw [h1m]
  have hsub :
      (((1 : Day.Ordinal).val : ZMod 7) + effectiveMonthCode y.isLeap m +
          centuryCode (y.toInt.ediv 100) + yearCode (y.toInt.emod 100).toNat) -
        (((1 : Day.Ordinal).val : ZMod 7) + effectiveMonthCode y.isLeap .january +
          centuryCode (y.toInt.ediv 100) + yearCode (y.toInt.emod 100).toNat) =
        effectiveMonthCode y.isLeap m - effectiveMonthCode y.isLeap .january := by
    ring
  rw [hsub, effectiveMonthCode_sub_january]

/-- In a non-leap year, the weekday shift from 1 January to 1 `m` equals `monthCode m`. -/
theorem weekdayCode_sub_january_first_nonleap {y : Year.Offset} (hy : y.isLeap = false)
    (m : Month.Ordinal) :
    weekdayCode (PlainDate.mk y m 1 (day_one_valid y m)).weekday -
      weekdayCode (PlainDate.mk y 1 1 (day_one_valid y 1)).weekday =
      monthCode m := by
  rw [weekdayCode_sub_january_first, hy, ← monthCode_eq_cumulativeDays]

/-- In a leap year, the weekday of 1 `m` is reduced by `1` in `ZMod 7` for January and February
relative to `(1 + M + C + Y) mod 7`. -/
theorem weekdayCode_first_of_month_leap {y : Year.Offset} (hy : y.isLeap = true)
    (m : Month.Ordinal) :
    weekdayCode (PlainDate.mk y m 1 (day_one_valid y m)).weekday =
      if m = .january ∨ m = .february then
        (1 : ZMod 7) + monthCode m + centuryCode (y.toInt.ediv 100) +
          yearCode (y.toInt.emod 100).toNat - 1
      else
        (1 : ZMod 7) + monthCode m + centuryCode (y.toInt.ediv 100) +
          yearCode (y.toInt.emod 100).toNat := by
  rw [← gaussWeekdayCode_eq_weekdayCode, gaussWeekdayCode_def]
  dsimp only
  have h1 : ((1 : Day.Ordinal).val : ZMod 7) = 1 := by decide
  rw [h1, effectiveMonthCode_def, hy]
  simp only [true_and]
  split_ifs <;> ring

/-! ### Worked Examples from Section 3 -/

/-- Worked example: 25 December 1911 is Monday (`W = 2`). -/
theorem example_1911_12_25 :
    let d : PlainDate := ⟨1911, 12, 25, by decide⟩
    gaussWeekdayCode d = 2 ∧ d.weekday = .monday := by
  dsimp only
  have hm : (12 : Month.Ordinal) = .december := by decide
  have hd : ((25 : Day.Ordinal).val : ZMod 7) = 25 := by decide
  have hcC : centuryCode ((1911 : Year.Offset).toInt.ediv 100) = 1 := by
    rw [centuryCode_def]; decide
  have hcY : yearCode ((1911 : Year.Offset).toInt.emod 100).toNat = 6 := by
    rw [yearCode_def]; decide
  have hc : gaussWeekdayCode ⟨1911, 12, 25, by decide⟩ = 2 := by
    rw [gaussWeekdayCode_eq_unadjusted (by decide)]
    dsimp only
    rw [hm, monthCode_december, hd, hcC, hcY]
    decide
  refine ⟨hc, ?_⟩
  rw [← weekdayCode_inj, ← gaussWeekdayCode_eq_weekdayCode, hc, weekdayCode_monday]

/-- Worked example: 13 May 1693 is Wednesday (`W = 4`). -/
theorem example_1693_05_13 :
    let d : PlainDate := ⟨1693, 5, 13, by decide⟩
    gaussWeekdayCode d = 4 ∧ d.weekday = .wednesday := by
  dsimp only
  have hm : (5 : Month.Ordinal) = .may := by decide
  have hd : ((13 : Day.Ordinal).val : ZMod 7) = 13 := by decide
  have hcC : centuryCode ((1693 : Year.Offset).toInt.ediv 100) = 0 := by
    rw [centuryCode_def]; decide
  have hcY : yearCode ((1693 : Year.Offset).toInt.emod 100).toNat = 4 := by
    rw [yearCode_def]; decide
  have hc : gaussWeekdayCode ⟨1693, 5, 13, by decide⟩ = 4 := by
    rw [gaussWeekdayCode_eq_unadjusted (by decide)]
    dsimp only
    rw [hm, monthCode_may, hd, hcC, hcY]
    decide
  refine ⟨hc, ?_⟩
  rw [← weekdayCode_inj, ← gaussWeekdayCode_eq_weekdayCode, hc, weekdayCode_wednesday]

/-- Worked example: 18 January 1743 is Friday (`W = 6`). -/
theorem example_1743_01_18 :
    let d : PlainDate := ⟨1743, 1, 18, by decide⟩
    gaussWeekdayCode d = 6 ∧ d.weekday = .friday := by
  dsimp only
  have hm : (1 : Month.Ordinal) = .january := by decide
  have hd : ((18 : Day.Ordinal).val : ZMod 7) = 18 := by decide
  have hcC : centuryCode ((1743 : Year.Offset).toInt.ediv 100) = 5 := by
    rw [centuryCode_def]; decide
  have hcY : yearCode ((1743 : Year.Offset).toInt.emod 100).toNat = 4 := by
    rw [yearCode_def]; decide
  have hc : gaussWeekdayCode ⟨1743, 1, 18, by decide⟩ = 6 := by
    rw [gaussWeekdayCode_eq_unadjusted (by decide)]
    dsimp only
    rw [hm, monthCode_january, hd, hcC, hcY]
    decide
  refine ⟨hc, ?_⟩
  rw [← weekdayCode_inj, ← gaussWeekdayCode_eq_weekdayCode, hc, weekdayCode_friday]

/-- Worked example: 23 February 2004 (leap year) is Monday (`W = 2`). -/
theorem example_2004_02_23 :
    let d : PlainDate := ⟨2004, 2, 23, by decide⟩
    gaussWeekdayCode d = 2 ∧ d.weekday = .monday := by
  dsimp only
  have hm : (2 : Month.Ordinal) = .february := by decide
  have hd : ((23 : Day.Ordinal).val : ZMod 7) = 23 := by decide
  have hcC : centuryCode ((2004 : Year.Offset).toInt.ediv 100) = 0 := by
    rw [centuryCode_def]; decide
  have hcY : yearCode ((2004 : Year.Offset).toInt.emod 100).toNat = 5 := by
    rw [yearCode_def]; decide
  have hc : gaussWeekdayCode ⟨2004, 2, 23, by decide⟩ = 2 := by
    rw [gaussWeekdayCode_eq_leapJanFeb (by decide)]
    dsimp only
    rw [hm, monthCode_february, hd, hcC, hcY]
    decide
  refine ⟨hc, ?_⟩
  rw [← weekdayCode_inj, ← gaussWeekdayCode_eq_weekdayCode, hc, weekdayCode_monday]

/-- Worked example: 29 January 2048 (leap year) is Wednesday (`W = 4`). -/
theorem example_2048_01_29 :
    let d : PlainDate := ⟨2048, 1, 29, by decide⟩
    gaussWeekdayCode d = 4 ∧ d.weekday = .wednesday := by
  dsimp only
  have hm : (1 : Month.Ordinal) = .january := by decide
  have hd : ((29 : Day.Ordinal).val : ZMod 7) = 29 := by decide
  have hcC : centuryCode ((2048 : Year.Offset).toInt.ediv 100) = 0 := by
    rw [centuryCode_def]; decide
  have hcY : yearCode ((2048 : Year.Offset).toInt.emod 100).toNat = 4 := by
    rw [yearCode_def]; decide
  have hc : gaussWeekdayCode ⟨2048, 1, 29, by decide⟩ = 4 := by
    rw [gaussWeekdayCode_eq_leapJanFeb (by decide)]
    dsimp only
    rw [hm, monthCode_january, hd, hcC, hcY]
    decide
  refine ⟨hc, ?_⟩
  rw [← weekdayCode_inj, ← gaussWeekdayCode_eq_weekdayCode, hc, weekdayCode_wednesday]

end Papers.arxiv_2402_04085
