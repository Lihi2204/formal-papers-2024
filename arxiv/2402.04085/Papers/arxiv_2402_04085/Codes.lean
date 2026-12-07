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
public import Std.Time.Date.PlainDate

import all Std.Time.Date.Unit.Month
import all Std.Time.Date.Unit.Weekday
import all Std.Time.Date.Unit.Year
import Mathlib.Tactic.FinCases

/-!
# Calendar Codes and Leap-Year Arithmetic

This module formalizes the calendar code tables, modular-arithmetic generating formulas, and leap
year definition from Section 3 of Kwara Nantomah's note *On Gauss Calendar Formula: An Application
of Modular Arithmetic* (`arXiv:2402.04085v2`), built on `Std.Time` calendar types and `ZMod 7`.

## Main declarations

- `isLeapYear_iff`, `isLeapYear_nat_iff`: divisibility characterization of
  `Std.Time.Year.Offset.isLeap`.
- `sundayFirstPos`, `weekdayCodeNat`, `weekdayCode`, `weekdayEquivZMod`: weekday numbering
  and Table 1 (`Code(W) = P mod 7`).
- `monthCodeNat`, `monthCode`, `effectiveMonthCode`, `monthCodeNat_eq_cumulativeDays_mod_seven`:
  month codes from Table 2 and their generating formula from cumulative prior month lengths.
- `centuryCodeNat`, `centuryCode`, `centuryCode_add_four`: century codes from Table 3.
- `yearCodeNat`, `yearCode`, `yearCodeTable`, `yearCodeTable_eq_yearCodeNat`, `yearCode_add_28`:
  two-digit year codes from Table 4, exact verification across `00..99`, and 28-year periodicity.

## Source correspondence

- Section 2 (`main.tex:112`) and Definition (Leap Year) (`main.tex:123-125`): `isLeapYear_iff`,
  `leapYear_examples`, `nonLeapYear_examples`, `centuryLeapYear_examples`.
- Table 1 (`tab:Code-W`, `main.tex:143-155`) and Remark (`main.tex:306-312`): `weekdayCode`,
  `weekdayCodeNat`, `weekdayEquivZMod`.
- Table 2 (`tab:Code-M`, `main.tex:159-173`) and Remark (`main.tex:317-325`): `monthCode`,
  `effectiveMonthCode`, `monthCode_eq_cumulativeDays`.
- Table 3 (`tab:Code-C`, `main.tex:178-196`) and Remark (`main.tex:330-336`): `centuryCode`,
  `centuryCodeNat`.
- Table 4 (`tab:Code-Y`, `main.tex:238-300`) and Remark (`main.tex:340-346`): `yearCode`,
  `yearCodeTable_eq_yearCodeNat`.

## Formalization Notes

None for the definitions and Tables 1–4 in this module.
-/

public section

namespace Papers.arxiv_2402_04085

open Std.Time

/-! ### Leap Years -/

private theorem int_tmod_eq_zero_iff_dvd {a b : ℤ} (hb : 0 < b) :
    a.tmod b = 0 ↔ b ∣ a := by
  rw [Int.tmod_eq_emod]
  simp only [Int.dvd_iff_emod_eq_zero]
  have h1 : 0 ≤ a % b := Int.emod_nonneg a (Int.ne_of_gt hb)
  have h2 : a % b < b := Int.emod_lt_of_pos a hb
  have habs : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg (Int.le_of_lt hb)
  split_ifs with h
  · simp
  · rw [habs]
    constructor <;> intro h' <;> omega

/-- A Gregorian year offset `y` is a leap year iff it is divisible by `4` and either not
divisible by `100` or divisible by `400`. -/
theorem isLeapYear_iff (y : ℤ) :
    (Year.Offset.ofInt y).isLeap = true ↔ 4 ∣ y ∧ (¬ 100 ∣ y ∨ 400 ∣ y) := by
  simp only [Year.Offset.isLeap, Year.Offset.ofInt, Year.Offset.toInt,
    decide_eq_true_eq, ne_eq,
    int_tmod_eq_zero_iff_dvd (by decide : (0 : ℤ) < 4),
    int_tmod_eq_zero_iff_dvd (by decide : (0 : ℤ) < 100),
    int_tmod_eq_zero_iff_dvd (by decide : (0 : ℤ) < 400)]

/-- Natural-number version of `isLeapYear_iff`. -/
theorem isLeapYear_nat_iff (y : ℕ) :
    (Year.Offset.ofNat y).isLeap = true ↔ 4 ∣ y ∧ (¬ 100 ∣ y ∨ 400 ∣ y) := by
  have h := isLeapYear_iff (y : ℤ)
  have hof : Year.Offset.ofNat y = Year.Offset.ofInt (y : ℤ) := rfl
  rw [hof, h]
  norm_cast

/-- Verification that `1704, 1824, 1908, 2000, 2024, 3600` are Gregorian leap years. -/
theorem leapYear_examples :
    (Year.Offset.ofNat 1704).isLeap = true ∧
    (Year.Offset.ofNat 1824).isLeap = true ∧
    (Year.Offset.ofNat 1908).isLeap = true ∧
    (Year.Offset.ofNat 2000).isLeap = true ∧
    (Year.Offset.ofNat 2024).isLeap = true ∧
    (Year.Offset.ofNat 3600).isLeap = true := by
  decide

/-- Verification that `1500, 1998, 2015, 2025, 2500` are Gregorian non-leap years. -/
theorem nonLeapYear_examples :
    (Year.Offset.ofNat 1500).isLeap = false ∧
    (Year.Offset.ofNat 1998).isLeap = false ∧
    (Year.Offset.ofNat 2015).isLeap = false ∧
    (Year.Offset.ofNat 2025).isLeap = false ∧
    (Year.Offset.ofNat 2500).isLeap = false := by
  decide

/-- Verification of the century-year examples: `1600, 2000, 2400, 2800, 3200` are leap years,
whereas `1700, 1800, 1900, 2100, 2200, 2300` are not leap years. -/
theorem centuryLeapYear_examples :
    ((Year.Offset.ofNat 1600).isLeap = true ∧
      (Year.Offset.ofNat 2000).isLeap = true ∧
      (Year.Offset.ofNat 2400).isLeap = true ∧
      (Year.Offset.ofNat 2800).isLeap = true ∧
      (Year.Offset.ofNat 3200).isLeap = true) ∧
    ((Year.Offset.ofNat 1700).isLeap = false ∧
      (Year.Offset.ofNat 1800).isLeap = false ∧
      (Year.Offset.ofNat 1900).isLeap = false ∧
      (Year.Offset.ofNat 2100).isLeap = false ∧
      (Year.Offset.ofNat 2200).isLeap = false ∧
      (Year.Offset.ofNat 2300).isLeap = false) := by
  decide

/-! ### Weekday Codes (Table 1) -/

/-- Position `P ∈ {1, ..., 7}` of a weekday in a Sunday-first week (`Sunday = 1` through
`Saturday = 7`). -/
def sundayFirstPos : Weekday → ℕ
  | .sunday => 1
  | .monday => 2
  | .tuesday => 3
  | .wednesday => 4
  | .thursday => 5
  | .friday => 6
  | .saturday => 7

@[simp] theorem sundayFirstPos_sunday : sundayFirstPos .sunday = 1 := by simp [sundayFirstPos]
@[simp] theorem sundayFirstPos_monday : sundayFirstPos .monday = 2 := by simp [sundayFirstPos]
@[simp] theorem sundayFirstPos_tuesday : sundayFirstPos .tuesday = 3 := by simp [sundayFirstPos]
@[simp] theorem sundayFirstPos_wednesday : sundayFirstPos .wednesday = 4 := by
  simp [sundayFirstPos]
@[simp] theorem sundayFirstPos_thursday : sundayFirstPos .thursday = 5 := by simp [sundayFirstPos]
@[simp] theorem sundayFirstPos_friday : sundayFirstPos .friday = 6 := by simp [sundayFirstPos]
@[simp] theorem sundayFirstPos_saturday : sundayFirstPos .saturday = 7 := by simp [sundayFirstPos]

/-- Natural-number weekday code `Code(W) = P mod 7` (`0` for Saturday through `6` for Friday). -/
def weekdayCodeNat (w : Weekday) : ℕ :=
  sundayFirstPos w % 7

theorem weekdayCodeNat_def (w : Weekday) : weekdayCodeNat w = sundayFirstPos w % 7 := by
  rw [weekdayCodeNat]

@[simp] theorem weekdayCodeNat_saturday : weekdayCodeNat .saturday = 0 := by
  simp [weekdayCodeNat]
@[simp] theorem weekdayCodeNat_sunday : weekdayCodeNat .sunday = 1 := by
  simp [weekdayCodeNat]
@[simp] theorem weekdayCodeNat_monday : weekdayCodeNat .monday = 2 := by
  simp [weekdayCodeNat]
@[simp] theorem weekdayCodeNat_tuesday : weekdayCodeNat .tuesday = 3 := by
  simp [weekdayCodeNat]
@[simp] theorem weekdayCodeNat_wednesday : weekdayCodeNat .wednesday = 4 := by
  simp [weekdayCodeNat]
@[simp] theorem weekdayCodeNat_thursday : weekdayCodeNat .thursday = 5 := by
  simp [weekdayCodeNat]
@[simp] theorem weekdayCodeNat_friday : weekdayCodeNat .friday = 6 := by
  simp [weekdayCodeNat]

/-- Modular weekday code in `ZMod 7` (`0` = Saturday, `1` = Sunday, ..., `6` = Friday). -/
def weekdayCode (w : Weekday) : ZMod 7 :=
  (sundayFirstPos w : ZMod 7)

theorem weekdayCode_def (w : Weekday) : weekdayCode w = (sundayFirstPos w : ZMod 7) := by
  rw [weekdayCode]

@[simp] theorem weekdayCode_saturday : weekdayCode .saturday = 0 := by
  rw [weekdayCode_def, sundayFirstPos_saturday]; decide
@[simp] theorem weekdayCode_sunday : weekdayCode .sunday = 1 := by
  simp [weekdayCode]
@[simp] theorem weekdayCode_monday : weekdayCode .monday = 2 := by
  simp [weekdayCode]
@[simp] theorem weekdayCode_tuesday : weekdayCode .tuesday = 3 := by
  simp [weekdayCode]
@[simp] theorem weekdayCode_wednesday : weekdayCode .wednesday = 4 := by
  simp [weekdayCode]
@[simp] theorem weekdayCode_thursday : weekdayCode .thursday = 5 := by
  simp [weekdayCode]
@[simp] theorem weekdayCode_friday : weekdayCode .friday = 6 := by
  simp [weekdayCode]

/-- The canonical representative `(weekdayCode w).val` agrees with `weekdayCodeNat w`. -/
theorem weekdayCode_val (w : Weekday) : (weekdayCode w).val = weekdayCodeNat w := by
  cases w <;> decide

/-- Relation between `weekdayCode` and `Std.Time.Weekday.toOrdinal` (`Monday = 1..Sunday = 7`). -/
theorem weekdayCode_eq_toOrdinal (w : Weekday) :
    weekdayCode w = ((w.toOrdinal.val + 1 : ℤ) : ZMod 7) := by
  cases w <;> decide

/-- Inverse map from `ZMod 7` to `Std.Time.Weekday` matching the Sunday-first weekday
code table (`0` = Saturday, `1` = Sunday, ..., `6` = Friday). -/
def weekdayOfZMod (x : ZMod 7) : Weekday :=
  match x.val with
  | 0 => .saturday
  | 1 => .sunday
  | 2 => .monday
  | 3 => .tuesday
  | 4 => .wednesday
  | 5 => .thursday
  | _ => .friday

@[simp] theorem weekdayOfZMod_zero : weekdayOfZMod 0 = .saturday := by
  simp only [weekdayOfZMod]; decide
@[simp] theorem weekdayOfZMod_one : weekdayOfZMod 1 = .sunday := by
  simp only [weekdayOfZMod]; decide
@[simp] theorem weekdayOfZMod_two : weekdayOfZMod 2 = .monday := by
  simp only [weekdayOfZMod]; decide
@[simp] theorem weekdayOfZMod_three : weekdayOfZMod 3 = .tuesday := by
  simp only [weekdayOfZMod]; decide
@[simp] theorem weekdayOfZMod_four : weekdayOfZMod 4 = .wednesday := by
  simp only [weekdayOfZMod]; decide
@[simp] theorem weekdayOfZMod_five : weekdayOfZMod 5 = .thursday := by
  simp only [weekdayOfZMod]; decide
@[simp] theorem weekdayOfZMod_six : weekdayOfZMod 6 = .friday := by
  simp only [weekdayOfZMod]; decide

/-- Bijection between `Std.Time.Weekday` and `ZMod 7` induced by the Sunday-first weekday
code table. -/
def weekdayEquivZMod : Weekday ≃ ZMod 7 where
  toFun := weekdayCode
  invFun := weekdayOfZMod
  left_inv w := by cases w <;> simp
  right_inv x := by
    have hv : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 ∨ x.val = 5 ∨
        x.val = 6 := by
      have hx : x.val < 7 := ZMod.val_lt x
      omega
    rw [← ZMod.natCast_zmod_val x]
    rcases hv with h | h | h | h | h | h | h <;> (rw [h]; simp)

@[simp] theorem weekdayEquivZMod_apply (w : Weekday) :
    weekdayEquivZMod w = weekdayCode w := by
  rfl

@[simp] theorem weekdayEquivZMod_symm_apply (x : ZMod 7) :
    weekdayEquivZMod.symm x = weekdayOfZMod x := by
  rfl

@[simp] theorem weekdayOfZMod_weekdayCode (w : Weekday) :
    weekdayOfZMod (weekdayCode w) = w :=
  weekdayEquivZMod.left_inv w

@[simp] theorem weekdayCode_weekdayOfZMod (x : ZMod 7) :
    weekdayCode (weekdayOfZMod x) = x :=
  weekdayEquivZMod.right_inv x

@[simp] theorem weekdayCode_inj {w₁ w₂ : Weekday} :
    weekdayCode w₁ = weekdayCode w₂ ↔ w₁ = w₂ :=
  weekdayEquivZMod.injective.eq_iff

/-! ### Month Codes (Table 2) -/

/-- Non-leap natural-number month code in `{0, ..., 6}`. -/
def monthCodeNat (m : Month.Ordinal) : ℕ :=
  match m.toNat with
  | 1 => 0
  | 2 => 3
  | 3 => 3
  | 4 => 6
  | 5 => 1
  | 6 => 4
  | 7 => 6
  | 8 => 2
  | 9 => 5
  | 10 => 0
  | 11 => 3
  | _ => 5

@[simp] theorem monthCodeNat_january : monthCodeNat .january = 0 := by decide
@[simp] theorem monthCodeNat_february : monthCodeNat .february = 3 := by decide
@[simp] theorem monthCodeNat_march : monthCodeNat .march = 3 := by decide
@[simp] theorem monthCodeNat_april : monthCodeNat .april = 6 := by decide
@[simp] theorem monthCodeNat_may : monthCodeNat .may = 1 := by decide
@[simp] theorem monthCodeNat_june : monthCodeNat .june = 4 := by decide
@[simp] theorem monthCodeNat_july : monthCodeNat .july = 6 := by decide
@[simp] theorem monthCodeNat_august : monthCodeNat .august = 2 := by decide
@[simp] theorem monthCodeNat_september : monthCodeNat .september = 5 := by decide
@[simp] theorem monthCodeNat_october : monthCodeNat .october = 0 := by decide
@[simp] theorem monthCodeNat_november : monthCodeNat .november = 3 := by decide
@[simp] theorem monthCodeNat_december : monthCodeNat .december = 5 := by decide

/-- Modular non-leap month code in `ZMod 7`. -/
def monthCode (m : Month.Ordinal) : ZMod 7 :=
  (monthCodeNat m : ZMod 7)

theorem monthCode_def (m : Month.Ordinal) : monthCode m = (monthCodeNat m : ZMod 7) := by
  rw [monthCode]

@[simp] theorem monthCode_january : monthCode .january = 0 := by simp [monthCode]
@[simp] theorem monthCode_february : monthCode .february = 3 := by simp [monthCode]
@[simp] theorem monthCode_march : monthCode .march = 3 := by simp [monthCode]
@[simp] theorem monthCode_april : monthCode .april = 6 := by simp [monthCode]
@[simp] theorem monthCode_may : monthCode .may = 1 := by simp [monthCode]
@[simp] theorem monthCode_june : monthCode .june = 4 := by simp [monthCode]
@[simp] theorem monthCode_july : monthCode .july = 6 := by simp [monthCode]
@[simp] theorem monthCode_august : monthCode .august = 2 := by simp [monthCode]
@[simp] theorem monthCode_september : monthCode .september = 5 := by simp [monthCode]
@[simp] theorem monthCode_october : monthCode .october = 0 := by simp [monthCode]
@[simp] theorem monthCode_november : monthCode .november = 3 := by simp [monthCode]
@[simp] theorem monthCode_december : monthCode .december = 5 := by simp [monthCode]

/-- Helper case-split lemma for `Std.Time.Month.Ordinal` across months `1..12`. -/
theorem monthOrdinal_cases {P : Month.Ordinal → Prop}
    (h1 : P .january) (h2 : P .february) (h3 : P .march) (h4 : P .april)
    (h5 : P .may) (h6 : P .june) (h7 : P .july) (h8 : P .august)
    (h9 : P .september) (h10 : P .october) (h11 : P .november) (h12 : P .december)
    (m : Month.Ordinal) : P m := by
  rcases m with ⟨v, hv1, hv2⟩
  have hv : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨
      v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 := by omega
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12

/-- For every month, `monthCodeNat m` equals `T mod 7`, where `T` is the cumulative number of
days of previous months in a non-leap year. -/
theorem monthCodeNat_eq_cumulativeDays_mod_seven (m : Month.Ordinal) :
    monthCodeNat m = (Month.Ordinal.cumulativeDays false m).val.toNat % 7 := by
  induction m using monthOrdinal_cases <;> decide

/-- Modular version of `monthCodeNat_eq_cumulativeDays_mod_seven` in `ZMod 7`. -/
theorem monthCode_eq_cumulativeDays (m : Month.Ordinal) :
    monthCode m = ((Month.Ordinal.cumulativeDays false m).val : ZMod 7) := by
  induction m using monthOrdinal_cases <;> decide

/-- Leap-adjusted month code in `ZMod 7`, reducing the codes of January and February by `1` in
a leap year. -/
def effectiveMonthCode (leap : Bool) (m : Month.Ordinal) : ZMod 7 :=
  if leap = true ∧ (m = .january ∨ m = .february) then monthCode m - 1 else monthCode m

theorem effectiveMonthCode_def (leap : Bool) (m : Month.Ordinal) :
    effectiveMonthCode leap m =
      if leap = true ∧ (m = .january ∨ m = .february) then monthCode m - 1 else monthCode m := by
  rw [effectiveMonthCode]

@[simp] theorem effectiveMonthCode_false (m : Month.Ordinal) :
    effectiveMonthCode false m = monthCode m := by
  simp [effectiveMonthCode]

@[simp] theorem effectiveMonthCode_true_january :
    effectiveMonthCode true .january = 6 := by
  decide

@[simp] theorem effectiveMonthCode_true_february :
    effectiveMonthCode true .february = 2 := by
  decide

/-- Outside January and February, `effectiveMonthCode leap m` equals `monthCode m`. -/
theorem effectiveMonthCode_of_not_jan_feb (leap : Bool) {m : Month.Ordinal}
    (hm1 : m ≠ .january) (hm2 : m ≠ .february) :
    effectiveMonthCode leap m = monthCode m := by
  simp [effectiveMonthCode, hm1, hm2]

/-- Difference from January's effective code equals the cumulative prior days modulo `7` in both
leap and non-leap years. -/
theorem effectiveMonthCode_sub_january (leap : Bool) (m : Month.Ordinal) :
    effectiveMonthCode leap m - effectiveMonthCode leap .january =
      ((Month.Ordinal.cumulativeDays leap m).val : ZMod 7) := by
  cases leap <;> induction m using monthOrdinal_cases <;> decide

/-! ### Century Codes (Table 3) -/

/-- Natural-number century code `Code(C) = (2 * (3 - C mod 4) + 1) mod 7`. -/
def centuryCodeNat (c : ℕ) : ℕ :=
  (2 * (3 - c % 4) + 1) % 7

theorem centuryCodeNat_def (c : ℕ) :
    centuryCodeNat c = (2 * (3 - c % 4) + 1) % 7 := by
  rw [centuryCodeNat]

/-- Modular century code `((2 * (3 - c % 4) + 1 : ℤ) : ZMod 7)` for an integer century `c`. -/
def centuryCode (c : ℤ) : ZMod 7 :=
  ((2 * (3 - c % 4) + 1 : ℤ) : ZMod 7)

theorem centuryCode_def (c : ℤ) :
    centuryCode c = ((2 * (3 - c % 4) + 1 : ℤ) : ZMod 7) := by
  rw [centuryCode]

/-- Casting `centuryCodeNat c` into `ZMod 7` agrees with `centuryCode (c : ℤ)`. -/
theorem centuryCode_natCast (c : ℕ) :
    centuryCode (c : ℤ) = (centuryCodeNat c : ZMod 7) := by
  have hc : c % 4 ≤ 3 := Nat.lt_succ_iff.mp (Nat.mod_lt c (by decide))
  rw [centuryCode_def, centuryCodeNat_def, ZMod.natCast_mod]
  norm_cast

@[simp] theorem centuryCode_add_four (c : ℤ) :
    centuryCode (c + 4) = centuryCode c := by
  have hmod : (c + 4) % 4 = c % 4 := by omega
  simp [centuryCode, hmod]

@[simp] theorem centuryCodeNat_add_four (c : ℕ) :
    centuryCodeNat (c + 4) = centuryCodeNat c := by
  simp [centuryCodeNat, Nat.add_mod_right]

/-- Century code `0` when `c % 4 = 0`. -/
theorem centuryCodeNat_mod_zero {c : ℕ} (h : c % 4 = 0) : centuryCodeNat c = 0 := by
  simp [centuryCodeNat, h]

/-- Century code `5` when `c % 4 = 1`. -/
theorem centuryCodeNat_mod_one {c : ℕ} (h : c % 4 = 1) : centuryCodeNat c = 5 := by
  simp [centuryCodeNat, h]

/-- Century code `3` when `c % 4 = 2`. -/
theorem centuryCodeNat_mod_two {c : ℕ} (h : c % 4 = 2) : centuryCodeNat c = 3 := by
  simp [centuryCodeNat, h]

/-- Century code `1` when `c % 4 = 3`. -/
theorem centuryCodeNat_mod_three {c : ℕ} (h : c % 4 = 3) : centuryCodeNat c = 1 := by
  simp [centuryCodeNat, h]

/-- Verification of century codes for centuries `15..30`. -/
theorem centuryCodeNat_table3 :
    centuryCodeNat 15 = 1 ∧ centuryCodeNat 19 = 1 ∧ centuryCodeNat 23 = 1 ∧
      centuryCodeNat 27 = 1 ∧
    centuryCodeNat 16 = 0 ∧ centuryCodeNat 20 = 0 ∧ centuryCodeNat 24 = 0 ∧
      centuryCodeNat 28 = 0 ∧
    centuryCodeNat 17 = 5 ∧ centuryCodeNat 21 = 5 ∧ centuryCodeNat 25 = 5 ∧
      centuryCodeNat 29 = 5 ∧
    centuryCodeNat 18 = 3 ∧ centuryCodeNat 22 = 3 ∧ centuryCodeNat 26 = 3 ∧
      centuryCodeNat 30 = 3 := by
  decide

/-! ### Year Codes (Table 4) -/

/-- Natural-number year code `Code(Y) = (Y + ⌊Y / 4⌋) mod 7`. -/
def yearCodeNat (y : ℕ) : ℕ :=
  (y + y / 4) % 7

theorem yearCodeNat_def (y : ℕ) : yearCodeNat y = (y + y / 4) % 7 := by
  rw [yearCodeNat]

/-- Modular year code `((y + y / 4 : ℕ) : ZMod 7)` for `y : ℕ`. -/
def yearCode (y : ℕ) : ZMod 7 :=
  ((y + y / 4 : ℕ) : ZMod 7)

theorem yearCode_def (y : ℕ) : yearCode y = ((y + y / 4 : ℕ) : ZMod 7) := by
  rw [yearCode]

/-- Casting `yearCodeNat y` into `ZMod 7` agrees with `yearCode y`. -/
theorem yearCode_eq_yearCodeNat (y : ℕ) :
    yearCode y = (yearCodeNat y : ZMod 7) := by
  simp [yearCode, yearCodeNat, ZMod.natCast_mod]

private def yearCodeTableArray : Array ℕ :=
  #[0, 1, 2, 3, 5, 6, 0, 1, 3, 4, 5, 6, 1, 2, 3, 4, 6, 0, 1, 2, 4, 5, 6, 0, 2, 3,
    4, 5, 0, 1, 2, 3, 5, 6, 0, 1, 3, 4, 5, 6, 1, 2, 3, 4, 6, 0, 1, 2, 4, 5, 6, 0,
    2, 3, 4, 5, 0, 1, 2, 3, 5, 6, 0, 1, 3, 4, 5, 6, 1, 2, 3, 4, 6, 0, 1, 2, 4, 5,
    6, 0, 2, 3, 4, 5, 0, 1, 2, 3, 5, 6, 0, 1, 3, 4, 5, 6, 1, 2, 3, 4]

private theorem yearCodeTableArray_size : yearCodeTableArray.size = 100 := by
  decide

/-- The 100 explicit two-digit year code entries for `00..99`. -/
def yearCodeTable (y : Fin 100) : ℕ :=
  yearCodeTableArray[y.1]'(by rw [yearCodeTableArray_size]; exact y.2)

/-- Every two-digit year code entry in `00..99` matches `(Y + ⌊Y / 4⌋) mod 7`. -/
theorem yearCodeTable_eq_yearCodeNat (y : Fin 100) :
    yearCodeTable y = yearCodeNat y.1 := by
  fin_cases y <;> decide

/-- Period-28 invariance of `yearCodeNat`: `(y + 28 + (y + 28) / 4) ≡ (y + y / 4) (mod 7)`. -/
@[simp] theorem yearCodeNat_add_28 (y : ℕ) : yearCodeNat (y + 28) = yearCodeNat y := by
  simp only [yearCodeNat]
  have hdiv : (y + 28) / 4 = y / 4 + 7 := by omega
  rw [hdiv]
  have hsum : y + 28 + (y / 4 + 7) = y + y / 4 + 7 * 5 := by omega
  rw [hsum, Nat.add_mul_mod_self_left]

/-- Modular period-28 invariance of `yearCode`. -/
@[simp] theorem yearCode_add_28 (y : ℕ) : yearCode (y + 28) = yearCode y := by
  simp [yearCode_eq_yearCodeNat]

end Papers.arxiv_2402_04085
