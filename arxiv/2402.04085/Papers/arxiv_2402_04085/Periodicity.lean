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
public import Std.Time.Date.PlainDate

import all Std.Time.Date.Unit.Month
import all Std.Time.Date.Unit.Year
import Mathlib.Tactic.Ring

/-!
# Table 4 Reduction and Calendar Periodicity

This module formalizes Section 5(a) of Kwara Nantomah's note *On Gauss Calendar Formula: An
Application of Modular Arithmetic* (`arXiv:2402.04085v2`), including the 28-year Table 4
year-code reduction rules, full-year calendar equivalence `SameCalendar`, the sharp necessary
and sufficient criterion for 28-year calendar repetition (excluding non-leap century crossings),
and the unconditional 400-year Gregorian calendar period.

## Main declarations

- `yearCodeNat_zero_28_56_84`, `yearCodeNat_reduce_28`, `yearCodeNat_reduce_56`,
  `yearCodeNat_reduce_84`, `yearCodeNat_mod_28`: reduction of all two-digit year codes in
  Table 4 to `00..27`.
- `SameCalendar`, `sameCalendar_refl`, `sameCalendar_symm`, `sameCalendar_trans`,
  `sameCalendar_iff`: full-year calendar equivalence on `Std.Time.Year.Offset`.
- `sameCalendar_add_400`: unconditional 400-year Gregorian periodicity.
- `sameCalendar_add_28_iff`, `sameCalendar_add_28_same_century`: exact characterization of when
  a year `y` and `y + 28` have identical calendars.

## Source correspondence

- Concluding Remark (a) (`main.tex:534`): `yearCodeNat_zero_28_56_84`,
  `yearCodeNat_reduce_28`, `yearCodeNat_reduce_56`, `yearCodeNat_reduce_84`,
  `yearCodeNat_mod_28`, `SameCalendar`, `sameCalendar_add_28_iff`,
  `sameCalendar_add_28_same_century`, `sameCalendar_add_400`.

## Formalization Notes

See `Papers/arxiv_2402_04085/Errata.lean` and `README.md#formalization-notes` for explicit
counterexamples showing that 28-year full-calendar repetition fails across non-leap century
years (`1900`, `1896`, `1873`).
-/

public section

namespace Papers.arxiv_2402_04085

open Std.Time

/-! ### 28-Year Table Reduction (Section 5(a)) -/

/-- Two-digit years `00, 28, 56, 84` all share year code `0`. -/
theorem yearCodeNat_zero_28_56_84 :
    yearCodeNat 0 = 0 ∧ yearCodeNat 28 = 0 ∧ yearCodeNat 56 = 0 ∧ yearCodeNat 84 = 0 := by
  simp only [yearCodeNat_def]
  decide

/-- For `29 ≤ F ≤ 55`, subtracting `28` yields an index `≤ 27` with the same `yearCodeNat`. -/
theorem yearCodeNat_reduce_28 (F : ℕ) (h1 : 29 ≤ F) (h2 : F ≤ 55) :
    yearCodeNat F = yearCodeNat (F - 28) ∧ F - 28 ≤ 27 := by
  refine ⟨?_, by omega⟩
  have heq : F = (F - 28) + 28 := by omega
  conv_lhs => rw [heq]
  exact yearCodeNat_add_28 (F - 28)

/-- For `57 ≤ G ≤ 83`, subtracting `56` yields an index `≤ 27` with the same `yearCodeNat`. -/
theorem yearCodeNat_reduce_56 (G : ℕ) (h1 : 57 ≤ G) (h2 : G ≤ 83) :
    yearCodeNat G = yearCodeNat (G - 56) ∧ G - 56 ≤ 27 := by
  refine ⟨?_, by omega⟩
  have heq : G = (G - 56) + 28 + 28 := by omega
  conv_lhs => rw [heq]
  rw [yearCodeNat_add_28, yearCodeNat_add_28]

/-- For `85 ≤ H ≤ 99`, subtracting `84` yields an index `≤ 27` with the same `yearCodeNat`. -/
theorem yearCodeNat_reduce_84 (H : ℕ) (h1 : 85 ≤ H) (h2 : H ≤ 99) :
    yearCodeNat H = yearCodeNat (H - 84) ∧ H - 84 ≤ 27 := by
  refine ⟨?_, by omega⟩
  have heq : H = (H - 84) + 28 + 28 + 28 := by omega
  conv_lhs => rw [heq]
  rw [yearCodeNat_add_28, yearCodeNat_add_28, yearCodeNat_add_28]

/-- Every nonnegative integer year code reduces modulo `28` into `{0, ..., 27}`. -/
theorem yearCodeNat_mod_28 (y : ℕ) :
    yearCodeNat y = yearCodeNat (y % 28) ∧ y % 28 ≤ 27 := by
  refine ⟨?_, Nat.lt_succ_iff.mp (Nat.mod_lt y (by decide))⟩
  rw [yearCodeNat_def, yearCodeNat_def]
  have hsum : y + y / 4 = y % 28 + y % 28 / 4 + 7 * (5 * (y / 28)) := by omega
  rw [hsum, Nat.add_mul_mod_self_left]

/-! ### Full-Year Calendar Equivalence and Periodicity -/

/-- Two years `y₁` and `y₂` have identical calendars iff they have the same leap status and assign
the same weekday to every valid `(month, day)`. -/
def SameCalendar (y₁ y₂ : Year.Offset) : Prop :=
  y₁.isLeap = y₂.isLeap ∧
    ∀ (m : Month.Ordinal) (d : Day.Ordinal) (h₁ : y₁.Valid m d) (h₂ : y₂.Valid m d),
      (PlainDate.mk y₁ m d h₁).weekday = (PlainDate.mk y₂ m d h₂).weekday

theorem sameCalendar_def (y₁ y₂ : Year.Offset) :
    SameCalendar y₁ y₂ =
      (y₁.isLeap = y₂.isLeap ∧
        ∀ (m : Month.Ordinal) (d : Day.Ordinal) (h₁ : y₁.Valid m d) (h₂ : y₂.Valid m d),
          (PlainDate.mk y₁ m d h₁).weekday = (PlainDate.mk y₂ m d h₂).weekday) := by
  rw [SameCalendar]

/-- Reflexivity of `SameCalendar`. -/
theorem sameCalendar_refl (y : Year.Offset) : SameCalendar y y := by
  rw [sameCalendar_def]
  exact ⟨rfl, fun _ _ _ _ ↦ rfl⟩

/-- Symmetry of `SameCalendar`. -/
theorem sameCalendar_symm {y₁ y₂ : Year.Offset} (h : SameCalendar y₁ y₂) :
    SameCalendar y₂ y₁ := by
  rw [sameCalendar_def] at h ⊢
  exact ⟨h.1.symm, fun m d h₂ h₁ ↦ (h.2 m d h₁ h₂).symm⟩

/-- Transitivity of `SameCalendar`. -/
theorem sameCalendar_trans {y₁ y₂ y₃ : Year.Offset}
    (h₁₂ : SameCalendar y₁ y₂) (h₂₃ : SameCalendar y₂ y₃) :
    SameCalendar y₁ y₃ := by
  rw [sameCalendar_def] at h₁₂ h₂₃ ⊢
  refine ⟨h₁₂.1.trans h₂₃.1, fun m d hd₁ hd₃ ↦ ?_⟩
  have hd₂ : y₂.Valid m d := by
    change d.val ≤ (m.days y₂.isLeap).val
    rw [← h₁₂.1]
    exact hd₁
  exact (h₁₂.2 m d hd₁ hd₂).trans (h₂₃.2 m d hd₂ hd₃)

/-- `SameCalendar y₁ y₂` holds iff `y₁.isLeap = y₂.isLeap` and both years start on the same
weekday on 1 January. -/
theorem sameCalendar_iff (y₁ y₂ : Year.Offset) :
    SameCalendar y₁ y₂ ↔
      y₁.isLeap = y₂.isLeap ∧
        (PlainDate.mk y₁ 1 1 (day_one_valid y₁ 1)).weekday =
          (PlainDate.mk y₂ 1 1 (day_one_valid y₂ 1)).weekday := by
  rw [sameCalendar_def]
  constructor
  · intro ⟨hl, hw⟩
    exact ⟨hl, hw 1 1 (day_one_valid y₁ 1) (day_one_valid y₂ 1)⟩
  · rintro ⟨hl, hj1⟩
    refine ⟨hl, ?_⟩
    intro m d h₁ h₂
    rw [← weekdayCode_inj, ← gaussWeekdayCode_eq_weekdayCode, ← gaussWeekdayCode_eq_weekdayCode]
    have hj1c :
        gaussWeekdayCode (PlainDate.mk y₁ 1 1 (day_one_valid y₁ 1)) =
          gaussWeekdayCode (PlainDate.mk y₂ 1 1 (day_one_valid y₂ 1)) := by
      rw [gaussWeekdayCode_eq_weekdayCode, gaussWeekdayCode_eq_weekdayCode, hj1]
    rw [gaussWeekdayCode_def, gaussWeekdayCode_def] at hj1c ⊢
    dsimp only at hj1c ⊢
    have hm1 : (1 : Month.Ordinal) = .january := by decide
    rw [hm1] at hj1c
    have hcy :
        effectiveMonthCode y₁.isLeap .january + centuryCode (y₁.toInt.ediv 100) +
            yearCode (y₁.toInt.emod 100).toNat =
          effectiveMonthCode y₂.isLeap .january + centuryCode (y₂.toInt.ediv 100) +
            yearCode (y₂.toInt.emod 100).toNat :=
      add_left_cancel (a := ((1 : Day.Ordinal).val : ZMod 7)) (by
        calc ((1 : Day.Ordinal).val : ZMod 7) +
              (effectiveMonthCode y₁.isLeap .january + centuryCode (y₁.toInt.ediv 100) +
                yearCode (y₁.toInt.emod 100).toNat)
            = ((1 : Day.Ordinal).val : ZMod 7) + effectiveMonthCode y₁.isLeap .january +
                centuryCode (y₁.toInt.ediv 100) + yearCode (y₁.toInt.emod 100).toNat := by ring
          _ = ((1 : Day.Ordinal).val : ZMod 7) + effectiveMonthCode y₂.isLeap .january +
                centuryCode (y₂.toInt.ediv 100) + yearCode (y₂.toInt.emod 100).toNat := hj1c
          _ = ((1 : Day.Ordinal).val : ZMod 7) +
              (effectiveMonthCode y₂.isLeap .january + centuryCode (y₂.toInt.ediv 100) +
                yearCode (y₂.toInt.emod 100).toNat) := by ring)
    have hdiff :
        effectiveMonthCode y₁.isLeap m - effectiveMonthCode y₁.isLeap .january =
          effectiveMonthCode y₂.isLeap m - effectiveMonthCode y₂.isLeap .january := by
      rw [effectiveMonthCode_sub_january, effectiveMonthCode_sub_january, hl]
    calc (d.val : ZMod 7) + effectiveMonthCode y₁.isLeap m + centuryCode (y₁.toInt.ediv 100) +
          yearCode (y₁.toInt.emod 100).toNat
        = (d.val : ZMod 7) +
            (effectiveMonthCode y₁.isLeap m - effectiveMonthCode y₁.isLeap .january) +
            (effectiveMonthCode y₁.isLeap .january + centuryCode (y₁.toInt.ediv 100) +
              yearCode (y₁.toInt.emod 100).toNat) := by ring
      _ = (d.val : ZMod 7) +
            (effectiveMonthCode y₂.isLeap m - effectiveMonthCode y₂.isLeap .january) +
            (effectiveMonthCode y₂.isLeap .january + centuryCode (y₂.toInt.ediv 100) +
              yearCode (y₂.toInt.emod 100).toNat) := by rw [hdiff, hcy]
      _ = (d.val : ZMod 7) + effectiveMonthCode y₂.isLeap m + centuryCode (y₂.toInt.ediv 100) +
          yearCode (y₂.toInt.emod 100).toNat := by ring

private theorem sum_century_year_add_400 (y : ℤ) :
    centuryCode ((y + 400).ediv 100) + yearCode ((y + 400).emod 100).toNat =
      centuryCode (y.ediv 100) + yearCode (y.emod 100).toNat := by
  have hc : (y + 400).ediv 100 = y.ediv 100 + 4 := by
    change (y + 400) / 100 = y / 100 + 4
    omega
  have hm : (y + 400).emod 100 = y.emod 100 := by
    change (y + 400) % 100 = y % 100
    omega
  rw [hc, hm, centuryCode_add_four]

/-- Global 400-year Gregorian calendar period: every year `y` and `y + 400` have identical
calendars unconditionally. -/
theorem sameCalendar_add_400 (y : Year.Offset) :
    SameCalendar y (Year.Offset.ofInt (y.toInt + 400)) := by
  rw [sameCalendar_iff]
  have hy2 : (Year.Offset.ofInt (y.toInt + 400)).toInt = y.toInt + 400 := rfl
  have hl : y.isLeap = (Year.Offset.ofInt (y.toInt + 400)).isLeap := by
    have h1 : y.isLeap = true ↔ (Year.Offset.ofInt (y.toInt + 400)).isLeap = true := by
      have hy1 : Year.Offset.ofInt y.toInt = y := rfl
      conv_lhs => rw [← hy1]
      rw [isLeapYear_iff, isLeapYear_iff]
      constructor
      · rintro ⟨⟨k4, hk4⟩, h100 | ⟨k400, hk400⟩⟩
        · refine ⟨⟨k4 + 100, by omega⟩, Or.inl ?_⟩
          rintro ⟨t, ht⟩
          exact h100 ⟨t - 4, by omega⟩
        · exact ⟨⟨k4 + 100, by omega⟩, Or.inr ⟨k400 + 1, by omega⟩⟩
      · rintro ⟨⟨k4, hk4⟩, h100 | ⟨k400, hk400⟩⟩
        · refine ⟨⟨k4 - 100, by omega⟩, Or.inl ?_⟩
          rintro ⟨t, ht⟩
          exact h100 ⟨t + 4, by omega⟩
        · exact ⟨⟨k4 - 100, by omega⟩, Or.inr ⟨k400 - 1, by omega⟩⟩
    cases hb1 : y.isLeap <;> cases hb2 : (Year.Offset.ofInt (y.toInt + 400)).isLeap <;> simp_all
  refine ⟨hl, ?_⟩
  rw [← weekdayCode_inj, ← gaussWeekdayCode_eq_weekdayCode, ← gaussWeekdayCode_eq_weekdayCode,
    gaussWeekdayCode_def, gaussWeekdayCode_def]
  dsimp only
  rw [← hl, hy2, add_assoc (((1 : Day.Ordinal).val : ZMod 7) + effectiveMonthCode y.isLeap _),
    add_assoc (((1 : Day.Ordinal).val : ZMod 7) + effectiveMonthCode y.isLeap _),
    sum_century_year_add_400]

private theorem century_year_code_same_28_not_century_cross (y : ℤ)
    (hcross : y % 100 ≤ 71) :
    centuryCode ((y + 28).ediv 100) + yearCode ((y + 28).emod 100).toNat =
      centuryCode (y.ediv 100) + yearCode (y.emod 100).toNat := by
  have hy0 : 0 ≤ y % 100 := Int.emod_nonneg y (by decide)
  have hc : (y + 28).ediv 100 = y.ediv 100 := by
    change (y + 28) / 100 = y / 100
    omega
  have hm : ((y + 28).emod 100).toNat = (y.emod 100).toNat + 28 := by
    change ((y + 28) % 100).toNat = (y % 100).toNat + 28
    omega
  rw [hc, hm, yearCode_add_28]

private theorem century_year_code_cross_century (y : ℤ) (hcross : 72 ≤ y % 100) :
    centuryCode ((y + 28).ediv 100) + yearCode ((y + 28).emod 100).toNat =
      centuryCode (y.ediv 100) + yearCode (y.emod 100).toNat +
        (centuryCode (y.ediv 100 + 1) - centuryCode (y.ediv 100) + 1) := by
  have hy100 : y % 100 < 100 := Int.emod_lt_of_pos y (by decide)
  have hc : (y + 28).ediv 100 = y.ediv 100 + 1 := by
    change (y + 28) / 100 = y / 100 + 1
    omega
  have hm : ((y + 28).emod 100).toNat + 72 = (y.emod 100).toNat := by
    change ((y + 28) % 100).toNat + 72 = (y % 100).toNat
    omega
  have hyc :
      yearCode ((y + 28).emod 100).toNat = yearCode (y.emod 100).toNat + 1 := by
    let r : ℕ := ((y + 28).emod 100).toNat
    have hr : (y.emod 100).toNat = r + 72 := hm.symm
    rw [hr, yearCode_def, yearCode_def]
    have hdiv : (r + 72) / 4 = r / 4 + 18 := by omega
    rw [hdiv]
    have h91 : (91 : ZMod 7) = 0 := by decide
    push_cast
    calc (r : ZMod 7) + ((r / 4 : ℕ) : ZMod 7)
        = (r : ZMod 7) + 72 + (((r / 4 : ℕ) : ZMod 7) + 18) + 1 - 91 := by ring
      _ = (r : ZMod 7) + 72 + (((r / 4 : ℕ) : ZMod 7) + 18) + 1 - 0 := by rw [h91]
      _ = (r : ZMod 7) + 72 + (((r / 4 : ℕ) : ZMod 7) + 18) + 1 := by ring
  rw [hc, hyc]
  ring

private theorem century_step_eq_neg_one_iff (c : ℤ) :
    centuryCode (c + 1) - centuryCode c + 1 = 0 ↔ (c + 1) % 4 = 0 := by
  rw [centuryCode_def, centuryCode_def]
  have hc : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 := by omega
  rcases hc with h | h | h | h
  · have h1 : (c + 1) % 4 = 1 := by omega
    rw [h, h1]
    constructor <;> intro hz
    · exfalso; revert hz; decide
    · exfalso; omega
  · have h1 : (c + 1) % 4 = 2 := by omega
    rw [h, h1]
    constructor <;> intro hz
    · exfalso; revert hz; decide
    · exfalso; omega
  · have h1 : (c + 1) % 4 = 3 := by omega
    rw [h, h1]
    constructor <;> intro hz
    · exfalso; revert hz; decide
    · exfalso; omega
  · have h1 : (c + 1) % 4 = 0 := by omega
    refine iff_of_true ?_ h1
    rw [h, h1]
    decide

/-- Sharp criterion for 28-year calendar repetition: the calendar of year `y` matches that of
`y + 28` if and only if no non-leap century year `k` (`100 ∣ k ∧ ¬ 400 ∣ k`) lies in
`[y, y + 28]`. -/
theorem sameCalendar_add_28_iff (y : Year.Offset) :
    SameCalendar y (Year.Offset.ofInt (y.toInt + 28)) ↔
      ¬ ∃ k : ℤ, 100 ∣ k ∧ ¬ 400 ∣ k ∧ k - 28 ≤ y.toInt ∧ y.toInt ≤ k := by
  let yi : ℤ := y.toInt
  let y' : Year.Offset := Year.Offset.ofInt (yi + 28)
  have hyi : y = Year.Offset.ofInt yi := rfl
  have hyi' : y'.toInt = yi + 28 := rfl
  have hleap_y : y.isLeap = true ↔ 4 ∣ yi ∧ (¬ 100 ∣ yi ∨ 400 ∣ yi) := by
    rw [hyi, isLeapYear_iff]
  have hleap_y' : y'.isLeap = true ↔ 4 ∣ yi + 28 ∧ (¬ 100 ∣ yi + 28 ∨ 400 ∣ yi + 28) := by
    exact isLeapYear_iff (yi + 28)
  rw [sameCalendar_iff]
  by_cases hm71 : yi % 100 ≤ 71
  · by_cases hm0 : yi % 100 = 0
    · have h100 : (100 : ℤ) ∣ yi := Int.dvd_iff_emod_eq_zero.mpr hm0
      have h4_28 : (4 : ℤ) ∣ yi + 28 := by
        rcases h100 with ⟨t, ht⟩
        exact ⟨25 * t + 7, by omega⟩
      have hn100_28 : ¬ (100 : ℤ) ∣ yi + 28 := by
        intro ⟨t, ht⟩
        omega
      have hl' : y'.isLeap = true := hleap_y'.mpr ⟨h4_28, Or.inl hn100_28⟩
      by_cases h400 : (400 : ℤ) ∣ yi
      · have hl : y.isLeap = true := hleap_y.mpr ⟨by omega, Or.inr h400⟩
        have hno : ¬ ∃ k : ℤ, 100 ∣ k ∧ ¬ 400 ∣ k ∧ k - 28 ≤ yi ∧ yi ≤ k := by
          rintro ⟨k, hk100, hn400, hklo, hkhi⟩
          have hkeq : k = yi := by
            rcases hk100 with ⟨a, rfl⟩
            rcases h400 with ⟨b, rfl⟩
            omega
          exact hn400 (hkeq ▸ h400)
        refine iff_of_true ⟨hl.trans hl'.symm, ?_⟩ hno
        rw [← weekdayCode_inj, ← gaussWeekdayCode_eq_weekdayCode,
          ← gaussWeekdayCode_eq_weekdayCode, gaussWeekdayCode_def, gaussWeekdayCode_def]
        dsimp only
        rw [hl, hl', hyi',
          add_assoc (((1 : Day.Ordinal).val : ZMod 7) + effectiveMonthCode true _),
          add_assoc (((1 : Day.Ordinal).val : ZMod 7) + effectiveMonthCode true _),
          century_year_code_same_28_not_century_cross yi hm71]
      · have hl : y.isLeap = false := by
          by_contra hne
          have hlt : y.isLeap = true := Bool.eq_true_of_not_eq_false hne
          rcases (hleap_y.mp hlt).2 with hn100 | h400'
          · exact hn100 h100
          · exact h400 h400'
        have hex : ∃ k : ℤ, 100 ∣ k ∧ ¬ 400 ∣ k ∧ k - 28 ≤ yi ∧ yi ≤ k :=
          ⟨yi, h100, h400, by omega, le_rfl⟩
        refine iff_of_false ?_ (not_not.mpr hex)
        intro ⟨hle, _⟩
        rw [hl, hl'] at hle
        exact Bool.false_ne_true hle
    · have hy0 : 0 ≤ yi % 100 := Int.emod_nonneg yi (by decide)
      have hn100 : ¬ (100 : ℤ) ∣ yi := fun h ↦ hm0 (Int.dvd_iff_emod_eq_zero.mp h)
      have hn100_28 : ¬ (100 : ℤ) ∣ yi + 28 := by
        intro ⟨t, ht⟩
        omega
      have hl_iff : y.isLeap = true ↔ y'.isLeap = true := by
        rw [hleap_y, hleap_y']
        constructor <;> rintro ⟨h4, _⟩
        · exact ⟨by omega, Or.inl hn100_28⟩
        · exact ⟨by omega, Or.inl hn100⟩
      have hl : y.isLeap = y'.isLeap := Bool.eq_iff_iff.mpr hl_iff
      have hno : ¬ ∃ k : ℤ, 100 ∣ k ∧ ¬ 400 ∣ k ∧ k - 28 ≤ yi ∧ yi ≤ k := by
        rintro ⟨k, hk100, _, hklo, hkhi⟩
        rcases hk100 with ⟨t, rfl⟩
        omega
      refine iff_of_true ⟨hl, ?_⟩ hno
      rw [← weekdayCode_inj, ← gaussWeekdayCode_eq_weekdayCode,
        ← gaussWeekdayCode_eq_weekdayCode, gaussWeekdayCode_def, gaussWeekdayCode_def]
      dsimp only
      change _ + effectiveMonthCode y.isLeap _ + _ + _ =
        _ + effectiveMonthCode y'.isLeap _ + _ + _
      rw [hl, hyi',
        add_assoc (((1 : Day.Ordinal).val : ZMod 7) + effectiveMonthCode y'.isLeap _),
        add_assoc (((1 : Day.Ordinal).val : ZMod 7) + effectiveMonthCode y'.isLeap _),
        century_year_code_same_28_not_century_cross yi hm71]
  · have h72 : 72 ≤ yi % 100 := by omega
    have hy100 : yi % 100 < 100 := Int.emod_lt_of_pos yi (by decide)
    let k0 : ℤ := 100 * (yi / 100 + 1)
    have hk0_div : (100 : ℤ) ∣ k0 := ⟨yi / 100 + 1, rfl⟩
    have hk0_bounds : k0 - 28 ≤ yi ∧ yi ≤ k0 := by omega
    by_cases h400k : (400 : ℤ) ∣ k0
    · have hc4 : (yi.ediv 100 + 1) % 4 = 0 := by
        rcases h400k with ⟨t, ht⟩
        change (yi / 100 + 1) % 4 = 0
        omega
      have hl_iff : y.isLeap = true ↔ y'.isLeap = true := by
        rw [hleap_y, hleap_y']
        have hn100 : ¬ (100 : ℤ) ∣ yi := by omega
        constructor <;> rintro ⟨h4, _⟩
        · refine ⟨by omega, ?_⟩
          by_cases h100' : (100 : ℤ) ∣ yi + 28
          · right
            have : yi + 28 = k0 := by omega
            rw [this]
            exact h400k
          · exact Or.inl h100'
        · exact ⟨by omega, Or.inl hn100⟩
      have hl : y.isLeap = y'.isLeap := Bool.eq_iff_iff.mpr hl_iff
      have hno : ¬ ∃ k : ℤ, 100 ∣ k ∧ ¬ 400 ∣ k ∧ k - 28 ≤ yi ∧ yi ≤ k := by
        rintro ⟨k, hk100, hn400, hklo, hkhi⟩
        have hkeq : k = k0 := by
          rcases hk100 with ⟨t, rfl⟩
          omega
        exact hn400 (hkeq ▸ h400k)
      refine iff_of_true ⟨hl, ?_⟩ hno
      rw [← weekdayCode_inj, ← gaussWeekdayCode_eq_weekdayCode,
        ← gaussWeekdayCode_eq_weekdayCode, gaussWeekdayCode_def, gaussWeekdayCode_def]
      dsimp only
      change _ + effectiveMonthCode y.isLeap _ + _ + _ =
        _ + effectiveMonthCode y'.isLeap _ + _ + _
      rw [hl, hyi',
        add_assoc (((1 : Day.Ordinal).val : ZMod 7) + effectiveMonthCode y'.isLeap _),
        add_assoc (((1 : Day.Ordinal).val : ZMod 7) + effectiveMonthCode y'.isLeap _),
        century_year_code_cross_century yi h72,
        (century_step_eq_neg_one_iff (yi.ediv 100)).mpr hc4, add_zero]
    · have hex : ∃ k : ℤ, 100 ∣ k ∧ ¬ 400 ∣ k ∧ k - 28 ≤ yi ∧ yi ≤ k :=
        ⟨k0, hk0_div, h400k, hk0_bounds⟩
      refine iff_of_false ?_ (not_not.mpr hex)
      rintro ⟨hl, hw⟩
      by_cases hy72 : yi % 100 = 72
      · have h100' : (100 : ℤ) ∣ yi + 28 := by omega
        have hn400' : ¬ (400 : ℤ) ∣ yi + 28 := by
          have : yi + 28 = k0 := by omega
          rw [this]
          exact h400k
        have h4 : (4 : ℤ) ∣ yi := by omega
        have hn100 : ¬ (100 : ℤ) ∣ yi := by omega
        have hlt : y.isLeap = true := hleap_y.mpr ⟨h4, Or.inl hn100⟩
        have hlf : y'.isLeap = false := by
          by_contra hne
          have ht : y'.isLeap = true := Bool.eq_true_of_not_eq_false hne
          rcases (hleap_y'.mp ht).2 with h1 | h2
          · exact h1 h100'
          · exact hn400' h2
        rw [hlt, hlf] at hl
        exact absurd hl (by decide)
      · have hc4_ne : (yi.ediv 100 + 1) % 4 ≠ 0 := by
          intro hc0
          apply h400k
          exact ⟨(yi / 100 + 1) / 4, by
            change (yi / 100 + 1) % 4 = 0 at hc0
            omega⟩
        have hwc :
            gaussWeekdayCode (PlainDate.mk y 1 1 (day_one_valid y 1)) =
              gaussWeekdayCode (PlainDate.mk y' 1 1 (day_one_valid y' 1)) := by
          rw [gaussWeekdayCode_eq_weekdayCode, gaussWeekdayCode_eq_weekdayCode, hw]
        rw [gaussWeekdayCode_def, gaussWeekdayCode_def] at hwc
        dsimp only at hwc
        change _ + effectiveMonthCode y.isLeap _ + centuryCode (yi.ediv 100) +
            yearCode (yi.emod 100).toNat =
          _ + effectiveMonthCode y'.isLeap _ + centuryCode ((yi + 28).ediv 100) +
            yearCode ((yi + 28).emod 100).toNat at hwc
        rw [hl,
          add_assoc (((1 : Day.Ordinal).val : ZMod 7) + effectiveMonthCode y'.isLeap _),
          add_assoc (((1 : Day.Ordinal).val : ZMod 7) + effectiveMonthCode y'.isLeap _),
          century_year_code_cross_century yi h72] at hwc
        have hright :
            centuryCode (yi.ediv 100) + yearCode (yi.emod 100).toNat =
              centuryCode (yi.ediv 100) + yearCode (yi.emod 100).toNat +
                (centuryCode (yi.ediv 100 + 1) - centuryCode (yi.ediv 100) + 1) :=
          add_left_cancel hwc
        have hstep0 : centuryCode (yi.ediv 100 + 1) - centuryCode (yi.ediv 100) + 1 = 0 := by
          calc centuryCode (yi.ediv 100 + 1) - centuryCode (yi.ediv 100) + 1
              = (centuryCode (yi.ediv 100) + yearCode (yi.emod 100).toNat +
                  (centuryCode (yi.ediv 100 + 1) - centuryCode (yi.ediv 100) + 1)) -
                  (centuryCode (yi.ediv 100) + yearCode (yi.emod 100).toNat) := by ring
            _ = (centuryCode (yi.ediv 100) + yearCode (yi.emod 100).toNat) -
                  (centuryCode (yi.ediv 100) + yearCode (yi.emod 100).toNat) := by
                rw [← hright]
            _ = 0 := sub_self _
        exact hc4_ne ((century_step_eq_neg_one_iff (yi.ediv 100)).mp hstep0)

/-- Sufficient same-century criterion for 28-year calendar repetition: if `y` and `y + 28` share
the same century (`y / 100 = (y + 28) / 100`) and either `¬ 100 ∣ y` or `400 ∣ y`, then they have
identical calendars. -/
theorem sameCalendar_add_28_same_century (y : Year.Offset)
    (hc : y.toInt.ediv 100 = (y.toInt + 28).ediv 100)
    (hcent : ¬ (100 : ℤ) ∣ y.toInt ∨ (400 : ℤ) ∣ y.toInt) :
    SameCalendar y (Year.Offset.ofInt (y.toInt + 28)) := by
  rw [sameCalendar_add_28_iff]
  rintro ⟨k, hk100, hn400, hklo, hkhi⟩
  rcases hk100 with ⟨t, rfl⟩
  change y.toInt / 100 = (y.toInt + 28) / 100 at hc
  have hkeq : 100 * t = y.toInt := by omega
  rcases hcent with hn100 | h400
  · exact hn100 ⟨t, hkeq.symm⟩
  · exact hn400 (hkeq ▸ h400)

end Papers.arxiv_2402_04085
