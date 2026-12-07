module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwara Nantomah, "On Gauss Calendar Formula:
   An Application of Modular Arithmetic", arXiv:2402.04085 (v2),
   https://arxiv.org/abs/2402.04085v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2402_04085.Codes
public import Papers.arxiv_2402_04085.GaussFormula
public import Papers.arxiv_2402_04085.WeekdayDates
public import Papers.arxiv_2402_04085.Periodicity
public import Std.Time.Date.PlainDate

import all Std.Time.Date.PlainDate
import all Std.Time.Date.Unit.Day
import all Std.Time.Date.Unit.Month
import all Std.Time.Date.Unit.Weekday
import all Std.Time.Date.Unit.Year
import all Std.Time.Internal.Bounded
import all Std.Time.Internal.UnitVal

/-!
# Formalized Source Discrepancies (`arXiv:2402.04085v2`)

This module provides machine-checked counterexamples and exact boundary characterizations for
three mathematical discrepancies in the compiled LaTeX source `arXiv:2402.04085`
(`arXiv:2402.04085v2`), complementing `README.md#formalization-notes`.

## Main declarations

- `erratum_nantomahDF_zero_counterexample`, `erratum_nantomahDF_zero_iff`: January 1998
  Wednesday (`nantomahDateRaw 1998 .january .wednesday = 0 < 1`, whereas the true first
  Wednesday is `7`), and exact characterization of `nantomahDateRaw = 0`.
- `erratum_2080_02_arithmetic`: February 2080 Sunday worked example (`main.tex:519`), where
  `1 - (3 + 0 + 2) + 1 = -3` (not `-2`), so `(-3) mod 7 = 4 ≠ 5` (`2080-02-05` is Monday,
  while `2080-02-04` is Sunday, matching `[4, 11, 18, 25]`).
- `erratum_28yr_counterexample_1900_1928`, `erratum_28yr_counterexample_1896_1924`,
  `erratum_28yr_counterexample_1873_1901`, `erratum_28yr_repair_examples`: explicit Gregorian
  counterexamples disproving unrestricted 28-year calendar repetition across non-leap century
  boundaries (`main.tex:534`), together with verified examples (`1901`/`1929`, `1972`/`2000`)
  satisfying the sharp criterion `sameCalendar_add_28_iff`.

## Source correspondence

- Proposition (`prop:Nantomah-DF`) and Remark (`main.tex:443-458`):
  `erratum_nantomahDF_zero_counterexample`, `erratum_nantomahDF_zero_iff`.
- Section 4, fourth example (`main.tex:510-522`): `erratum_2080_02_arithmetic`.
- Concluding Remark (a) (`main.tex:534`): `erratum_28yr_counterexample_1900_1928`,
  `erratum_28yr_counterexample_1896_1924`, `erratum_28yr_counterexample_1873_1901`,
  `erratum_28yr_repair_examples`.

## Formalization Notes

This module contains the formal counterexamples for all three discrepancies listed in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_04085

open Std.Time

/-! ### Erratum 1: Zero Remainder in `prop:Nantomah-DF` (`main.tex:443-458`) -/

/-- Counterexample to taking `D = [W - (M + C + Y)] mod 7 ∈ {0, ..., 6}` literally as the first
date of the month: for Wednesdays in January 1998 (a Gregorian month),
`nantomahDateRaw 1998 .january .wednesday = 0`, which is `< 1`, whereas the true first Wednesday
is `7` and the full list is `[7, 14, 21, 28]`. -/
theorem erratum_nantomahDF_zero_counterexample :
    IsGregorianDate ⟨1998, 1, 7, by decide⟩ ∧
      nantomahDateRaw 1998 .january .wednesday = 0 ∧
      firstWeekdayDayNat (Year.Offset.ofNat 1998) .january .wednesday = 7 ∧
      (PlainDate.mk (Year.Offset.ofNat 1998) .january 7 (by decide)).weekday = .wednesday ∧
      (∀ (d : Day.Ordinal) (hd : (Year.Offset.ofNat 1998).Valid .january d),
        d.val < 7 → (PlainDate.mk (Year.Offset.ofNat 1998) .january d hd).weekday ≠ .wednesday) ∧
      weekdayDatesInMonth (Year.Offset.ofNat 1998) .january .wednesday = [7, 14, 21, 28] := by
  have hgreg : IsGregorianDate ⟨1998, 1, 7, by decide⟩ := by
    rw [isGregorianDate_def, gregorianStart_def]
    decide
  have hraw : nantomahDateRaw 1998 .january .wednesday = 0 := by
    rw [nantomahDateRaw_def, centuryCodeNat_def, yearCodeNat_def, monthCodeNat_january,
      weekdayCodeNat_wednesday]
    decide
  have hfirst : firstWeekdayDayNat (Year.Offset.ofNat 1998) .january .wednesday = 7 :=
    firstWeekdayDayNat_eq_seven_of_zero (y := Year.Offset.ofNat 1998) (by decide) hraw
  have hw7 :
      (PlainDate.mk (Year.Offset.ofNat 1998) .january 7 (by decide)).weekday = .wednesday := by
    decide
  have hmin :
      ∀ (d : Day.Ordinal) (hd : (Year.Offset.ofNat 1998).Valid .january d),
        d.val < 7 →
          (PlainDate.mk (Year.Offset.ofNat 1998) .january d hd).weekday ≠ .wednesday := by
    intro d hd hlt hw
    have hle := (firstWeekdayDate_minimal hd hw).1
    rw [firstWeekdayDate_val, hfirst] at hle
    omega
  have hlist :
      weekdayDatesInMonth (Year.Offset.ofNat 1998) .january .wednesday = [7, 14, 21, 28] := by
    rw [weekdayDatesInMonth_def]
    dsimp only
    rw [hfirst, show (Year.Offset.ofNat 1998).isLeap = false by decide,
      show (Month.Ordinal.january.days false).val.toNat = 31 by decide]
    decide
  exact ⟨hgreg, hraw, hfirst, hw7, hmin, hlist⟩

/-- For any nonnegative year `y`, `nantomahDateRaw y.toInt.toNat m w = 0` holds if and only if
the first occurrence of weekday `w` in `(y, m)` falls on the `7`th of the month. -/
theorem erratum_nantomahDF_zero_iff {y : Year.Offset} (hy : 0 ≤ y.toInt)
    (m : Month.Ordinal) (w : Weekday) :
    nantomahDateRaw y.toInt.toNat m w = 0 ↔
      (PlainDate.mk y m 7 (by
        change (7 : Day.Ordinal).val ≤ (m.days y.isLeap).val
        have h27 : (27 : ℤ) < (m.days y.isLeap).val := Month.Ordinal.days_gt_27 y.isLeap m
        have h7 : (7 : Day.Ordinal).val = 7 := by decide
        rw [h7]
        omega)).weekday = w := by
  rw [weekday_eq_iff_day_mod_seven]
  dsimp only
  have h7cast : ((7 : Day.Ordinal).val : ZMod 7) = 0 := by decide
  rw [h7cast, eq_comm]
  constructor
  · intro hz
    have hval : (nantomahDateCode y m w).val = 0 := by
      rw [nantomahDateCode_val_eq_raw hy, hz]
    rw [← ZMod.natCast_zmod_val (nantomahDateCode y m w), hval]
    rfl
  · intro hz
    rw [← nantomahDateCode_val_eq_raw hy, ← hz]
    rfl

/-! ### Erratum 2: Arithmetic Slip in Section 4, February 2080 Example (`main.tex:519`) -/

/-- Counterexample to the intermediate computation `1 - (3 + 0 + 2) + 1 = -2` yielding `D = 5`
for Sundays in February 2080: the true difference is `-3`, giving `(-3) mod 7 = 4 ≠ 5`,
`2080-02-05` is Monday (not Sunday), and `2080-02-04` is Sunday, matching `[4, 11, 18, 25]`. -/
theorem erratum_2080_02_arithmetic :
    IsGregorianDate ⟨2080, 2, 4, by decide⟩ ∧
      (Year.Offset.ofNat 2080).isLeap = true ∧
      (weekdayCodeNat .sunday = 1 ∧ monthCodeNat .february = 3 ∧
        centuryCodeNat 20 = 0 ∧ yearCodeNat 80 = 2) ∧
      ((1 : ℤ) - (3 + 0 + 2) + 1 = -3 ∧ ((-3 : ℤ) % 7).toNat = 4 ∧
        ((-3 : ℤ) % 7).toNat ≠ 5) ∧
      nantomahDateRaw 2080 .february .sunday = 4 ∧
      (PlainDate.mk (Year.Offset.ofNat 2080) .february 5 (by decide)).weekday = .monday ∧
      (PlainDate.mk (Year.Offset.ofNat 2080) .february 4 (by decide)).weekday = .sunday ∧
      weekdayDatesInMonth (Year.Offset.ofNat 2080) .february .sunday = [4, 11, 18, 25] := by
  have hgreg : IsGregorianDate ⟨2080, 2, 4, by decide⟩ := by
    rw [isGregorianDate_def, gregorianStart_def]
    decide
  have hcodes :
      weekdayCodeNat .sunday = 1 ∧ monthCodeNat .february = 3 ∧
        centuryCodeNat 20 = 0 ∧ yearCodeNat 80 = 2 := by
    rw [weekdayCodeNat_sunday, monthCodeNat_february, centuryCodeNat_def, yearCodeNat_def]
    decide
  exact ⟨hgreg, by decide, hcodes, by decide, example_2080_02_sundays.1, by decide, by decide,
    example_2080_02_sundays.2⟩

/-! ### Erratum 3: Cross-Century Failure of 28-Year Repetition (`main.tex:534`) -/

/-- Counterexample to unrestricted 28-year full-calendar repetition: `1900` is a non-leap
Gregorian year starting on Monday, whereas `1928` is a leap Gregorian year starting on Sunday. -/
theorem erratum_28yr_counterexample_1900_1928 :
    IsGregorianDate ⟨1900, 1, 1, by decide⟩ ∧ IsGregorianDate ⟨1928, 1, 1, by decide⟩ ∧
      ¬ SameCalendar (Year.Offset.ofNat 1900) (Year.Offset.ofNat 1928) ∧
      (Year.Offset.ofNat 1900).isLeap = false ∧
      (Year.Offset.ofNat 1928).isLeap = true ∧
      (PlainDate.mk (Year.Offset.ofNat 1900) .january 1 (by decide)).weekday = .monday ∧
      (PlainDate.mk (Year.Offset.ofNat 1928) .january 1 (by decide)).weekday = .sunday := by
  have hg1 : IsGregorianDate ⟨1900, 1, 1, by decide⟩ := by
    rw [isGregorianDate_def, gregorianStart_def]; decide
  have hg2 : IsGregorianDate ⟨1928, 1, 1, by decide⟩ := by
    rw [isGregorianDate_def, gregorianStart_def]; decide
  have hnot : ¬ SameCalendar (Year.Offset.ofNat 1900) (Year.Offset.ofNat 1928) := by
    rw [sameCalendar_def]
    intro ⟨hl, _⟩
    have hl1 : (Year.Offset.ofNat 1900).isLeap = false := by decide
    have hl2 : (Year.Offset.ofNat 1928).isLeap = true := by decide
    rw [hl1, hl2] at hl
    exact Bool.false_ne_true hl
  exact ⟨hg1, hg2, hnot, by decide, by decide, by decide, by decide⟩

/-- Leap-to-leap counterexample across the `1900` boundary: both `1896` and `1924` are Gregorian
leap years, yet their calendars differ (`1896-03-01` is Sunday while `1924-03-01` is
Saturday). -/
theorem erratum_28yr_counterexample_1896_1924 :
    IsGregorianDate ⟨1896, 1, 1, by decide⟩ ∧ IsGregorianDate ⟨1924, 1, 1, by decide⟩ ∧
      (Year.Offset.ofNat 1896).isLeap = true ∧
      (Year.Offset.ofNat 1924).isLeap = true ∧
      ¬ SameCalendar (Year.Offset.ofNat 1896) (Year.Offset.ofNat 1924) ∧
      (PlainDate.mk (Year.Offset.ofNat 1896) .march 1 (by decide)).weekday = .sunday ∧
      (PlainDate.mk (Year.Offset.ofNat 1924) .march 1 (by decide)).weekday = .saturday := by
  have hg1 : IsGregorianDate ⟨1896, 1, 1, by decide⟩ := by
    rw [isGregorianDate_def, gregorianStart_def]; decide
  have hg2 : IsGregorianDate ⟨1924, 1, 1, by decide⟩ := by
    rw [isGregorianDate_def, gregorianStart_def]; decide
  have hnot : ¬ SameCalendar (Year.Offset.ofNat 1896) (Year.Offset.ofNat 1924) := by
    rw [sameCalendar_def]
    intro ⟨_, hw⟩
    have heq := hw .march 1 (by decide) (by decide)
    revert heq
    decide
  exact ⟨hg1, hg2, by decide, by decide, hnot, by decide, by decide⟩

/-- Non-leap-to-non-leap counterexample across `1900`: both `1873` and `1901` are Gregorian
non-leap years, yet their calendars differ (`1873-01-01` is Wednesday while `1901-01-01` is
Tuesday). -/
theorem erratum_28yr_counterexample_1873_1901 :
    IsGregorianDate ⟨1873, 1, 1, by decide⟩ ∧ IsGregorianDate ⟨1901, 1, 1, by decide⟩ ∧
      (Year.Offset.ofNat 1873).isLeap = false ∧
      (Year.Offset.ofNat 1901).isLeap = false ∧
      ¬ SameCalendar (Year.Offset.ofNat 1873) (Year.Offset.ofNat 1901) ∧
      (PlainDate.mk (Year.Offset.ofNat 1873) .january 1 (by decide)).weekday = .wednesday ∧
      (PlainDate.mk (Year.Offset.ofNat 1901) .january 1 (by decide)).weekday = .tuesday := by
  have hg1 : IsGregorianDate ⟨1873, 1, 1, by decide⟩ := by
    rw [isGregorianDate_def, gregorianStart_def]; decide
  have hg2 : IsGregorianDate ⟨1901, 1, 1, by decide⟩ := by
    rw [isGregorianDate_def, gregorianStart_def]; decide
  have hnot : ¬ SameCalendar (Year.Offset.ofNat 1873) (Year.Offset.ofNat 1901) := by
    rw [sameCalendar_iff]
    intro ⟨_, hw⟩
    revert hw
    decide
  exact ⟨hg1, hg2, by decide, by decide, hnot, by decide, by decide⟩

/-- Verified positive repair instances of `sameCalendar_add_28_iff`: `1901` repeats in `1929`,
and `1972` repeats in `2000` (since `400 ∣ 2000`). -/
theorem erratum_28yr_repair_examples :
    SameCalendar (Year.Offset.ofNat 1901) (Year.Offset.ofNat 1929) ∧
      SameCalendar (Year.Offset.ofNat 1972) (Year.Offset.ofNat 2000) := by
  refine ⟨?_, ?_⟩
  · have h1 : Year.Offset.ofNat 1929 = Year.Offset.ofInt ((Year.Offset.ofNat 1901).toInt + 28) :=
      rfl
    rw [h1, sameCalendar_add_28_iff]
    rintro ⟨k, ⟨t, rfl⟩, _, hlo, hhi⟩
    change (100 * t : ℤ) - 28 ≤ 1901 at hlo
    change (1901 : ℤ) ≤ 100 * t at hhi
    omega
  · have h2 : Year.Offset.ofNat 2000 = Year.Offset.ofInt ((Year.Offset.ofNat 1972).toInt + 28) :=
      rfl
    rw [h2, sameCalendar_add_28_iff]
    rintro ⟨k, ⟨t, rfl⟩, hn400, hlo, hhi⟩
    change (100 * t : ℤ) - 28 ≤ 1972 at hlo
    change (1972 : ℤ) ≤ 100 * t at hhi
    have ht : t = 20 := by omega
    subst ht
    exact hn400 (by decide)

end Papers.arxiv_2402_04085
