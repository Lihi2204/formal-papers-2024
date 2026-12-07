# On Gauss Calendar Formula: An Application of Modular Arithmetic (`arXiv:2402.04085v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Kwara Nantomah, *On Gauss Calendar Formula: An Application of Modular Arithmetic* (`arXiv:2402.04085v2`, 2024), connecting Gauss' weekday formula, the inverse weekday-dates-in-a-month formula, calendar code tables, and 28/400-year Gregorian periodicity directly to Lean's canonical `Std.Time.PlainDate` calendar and `ZMod 7`.

## Formalization Notes

The notes below record three mathematical discrepancies identified in the compiled LaTeX source `main.tex` (`arXiv:2402.04085v2`), together with machine-checked counterexamples and amended statements in `Papers/arxiv_2402_04085/Errata.lean`, `WeekdayDates.lean`, and `Periodicity.lean`.

### 1. Zero Remainder in `prop:Nantomah-DF` and Following Remark (`main.tex:443-458`)

- **Source statement (`arXiv:2402.04085v2`)**: Proposition `prop:Nantomah-DF` gives $D = [W - (M + C + Y)] \bmod 7$ (with $+1$ in January and February of leap years), and the immediately following Remark states that "$D$ in Proposition \ref{prop:Nantomah-DF} gives the first date of the particular week day. The other dates are obtained by adding $7$ to $D$ until you get the last date for the month."
- **Note**: Standard least nonnegative residues modulo $7$ take values in $\{0, 1, 2, 3, 4, 5, 6\}$, whereas valid calendar days in a month start at $1$. Whenever the first occurrence of weekday $W$ falls on the 7th of the month, the modular residue is $0$, which is not a valid day of the month.
- **Formalized counterexample**: `erratum_nantomahDF_zero_counterexample` (`Papers/arxiv_2402_04085/Errata.lean`) verifies that in January 1998 (a Gregorian month), `nantomahDateRaw 1998 .january .wednesday = 0 < 1`, whereas the true first Wednesday is `7` (`(PlainDate.mk 1998 1 7 ...).weekday = .wednesday`, with no earlier day `1 ≤ d < 7` being Wednesday) and the Wednesdays in January 1998 are `[7, 14, 21, 28]`. Theorem `erratum_nantomahDF_zero_iff` characterizes this edge case exactly.
- **Formalization**: Map residue `r = 0` to `7` (`firstWeekdayDayNat` / `firstWeekdayDate` in `WeekdayDates.lean`), while keeping the congruence statement `weekday_eq_iff_day_mod_seven` exact in `ZMod 7`.

### 2. Arithmetic Slip in Section 4, February 2080 Example (`main.tex:510-522`)

- **Source statement (`arXiv:2402.04085v2`)**: For Sundays in February 2080 (a leap year), `main.tex:519` writes $D = [1 - (3 + 0 + 2) + 1] \bmod 7 = (-2) \bmod 7 = 5$, while `main.tex:521` concludes that the Sundays in February 2080 are `4, 11, 18` and `25`.
- **Note**: $1 - (3 + 0 + 2) + 1 = -3$ rather than $-2$, and $(-3) \bmod 7 = 4$ rather than $5$.
- **Formalized counterexample**: `erratum_2080_02_arithmetic` (`Papers/arxiv_2402_04085/Errata.lean`) verifies that `1 - (3 + 0 + 2) + 1 = -3`, `((-3 : ℤ) % 7).toNat = 4 ≠ 5`, `(PlainDate.mk 2080 2 5 ...).weekday = .monday` (not Sunday), and `(PlainDate.mk 2080 2 4 ...).weekday = .sunday`, confirming `example_2080_02_sundays` (`[4, 11, 18, 25]`).

### 3. Unrestricted 28-Year Full-Calendar Repetition (`main.tex:534`)

- **Source statement (`arXiv:2402.04085v2`)**: Concluding Remark (a) begins: "The calendar of each year repeats itself entirely after every 28 years."
- **Note**: While the two-digit year code `yearCodeNat` (`\lfloor Y/4 \rfloor + Y \bmod 7`) is strictly periodic with period $28$ (`yearCodeNat_add_28`), full Gregorian year calendars fail to repeat after $28$ years whenever the closed interval $[y, y + 28]$ contains a non-leap century year $k$ ($100 \mid k$ and $400 \nmid k$): the century year itself loses February 29, and years crossing a non-leap century year experience a net weekday shift of $-1 \bmod 7$ (the century code drops by $2 \bmod 7$ across `17→18`, `18→19`, `21→22`, etc., whereas the two-digit year code step from $y_2$ to $y_2 - 72$ only adds $+1 \bmod 7$).
- **Formalized counterexamples**:
  - `erratum_28yr_counterexample_1900_1928`: `1900` is a non-leap year starting on Monday, whereas `1928` is a leap year starting on Sunday.
  - `erratum_28yr_counterexample_1896_1924`: both `1896` and `1924` are leap years, yet `1896-03-01` is Sunday while `1924-03-01` is Saturday.
  - `erratum_28yr_counterexample_1873_1901`: both `1873` and `1901` are non-leap years, yet `1873-01-01` is Wednesday while `1901-01-01` is Tuesday.
- **Formalization**: Theorem `sameCalendar_add_28_iff` (`Papers/arxiv_2402_04085/Periodicity.lean`) proves the exact necessary and sufficient criterion: `SameCalendar y (y + 28)` holds iff no non-leap century year $k$ lies in $[y, y + 28]$ (verified in `erratum_28yr_repair_examples` for `1901`/`1929` and across the 400-divisible leap century `1972`/`2000`), and `sameCalendar_add_400` establishes the unconditional 400-year Gregorian calendar period.

## Source & Attribution

- **Title**: *On Gauss Calendar Formula: An Application of Modular Arithmetic*
- **Author(s)**: Kwara Nantomah
- **Copyright**: Copyright © 2024 Kwara Nantomah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.04085 (`arXiv:2402.04085v2`); arXiv math.HO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**:
  - Gregorian leap-year criterion (`main.tex:123-125`) and worked leap/non-leap year examples on `Std.Time.Year.Offset`.
  - Calendar codes (`main.tex:143-346`): weekday bijection with `ZMod 7` (Table 1), month codes and cumulative prior day counts (Table 2), century codes (Table 3), and full `00..99` verification plus `28`-year periodicity of two-digit year codes (Table 4).
  - Gauss' calendar formula (`Proposition \ref{prop:Gauss-DF}`, `eqn:GDF-1`–`eqn:GDF-2`, `main.tex:129-138`): proved equivalent to `Std.Time.PlainDate.weekday` across all proleptic Gregorian dates and in natural-number form for Gregorian dates from 15 October 1582 onwards (`IsGregorianDate`, `main.tex:535`), together with the January-1 weekday-difference interpretation (`main.tex:317-325`) and all five Section 3 examples (`main.tex:355-431`).
  - Dates of particular weekdays in a month (`Proposition \ref{prop:Nantomah-DF}`, `eqn:Nant-DF-1`–`eqn:Nant-DF-2`, Remark at `main.tex:456-458`): exact modular characterization in `ZMod 7`, repaired first valid day (`1..7`, mapping `0 ↦ 7`), complete strictly increasing list of matching dates in the month (`weekdayDatesInMonth`), Gregorian-scope statement (`main.tex:535`), and all four Section 4 examples (`main.tex:461-522`, with the corrected remainder `4` for February 2080 matching `[4, 11, 18, 25]`).
  - Table 4 reduction rules (`main.tex:534`), full-year calendar equivalence `SameCalendar`, sharp necessary and sufficient criterion for 28-year repetition (`sameCalendar_add_28_iff`), unconditional 400-year Gregorian periodicity (`sameCalendar_add_400`), and machine-checked counterexamples for three source discrepancies in `## Formalization Notes`.
- **Historical background**: Section 2 (`main.tex:109-113`) summarizes historical calendar reforms informally; its mathematical content (the Gregorian leap-year rule and the 15 October 1582 start date) is formalized via `isLeapYear_iff`, `gregorianStart`, and `IsGregorianDate`.

## Module Structure

| Module | Paper Section | Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2402_04085.lean` | All | Root export module re-exporting all formalization leaves |
| `Papers/arxiv_2402_04085/Codes.lean` | Section 3 (`main.tex:123-346`) | Leap-year criterion, Tables 1–4 (`weekdayCode`, `monthCode`, `centuryCode`, `yearCode`), generating formulas, `28`-year `yearCode` period |
| `Papers/arxiv_2402_04085/GaussFormula.lean` | Sections 3, 5(b) (`main.tex:129-138, 317-431, 535`) | `IsGregorianDate`, `gaussWeekdayCode`, equivalence with `Std.Time.PlainDate.weekday`, January-1 weekday shift, five worked examples |
| `Papers/arxiv_2402_04085/WeekdayDates.lean` | Sections 4, 5(b) (`main.tex:443-522, 535`) | `nantomahDateCode`, `nantomahDateRaw`, repaired `firstWeekdayDate`, `weekdayDatesInMonth`, four worked examples |
| `Papers/arxiv_2402_04085/Periodicity.lean` | Section 5(a) (`main.tex:534`) | Table 4 reduction rules, `SameCalendar`, sharp 28-year repetition criterion, 400-year Gregorian period |
| `Papers/arxiv_2402_04085/Errata.lean` | Sections 4, 5(a) | Counterexamples and verified repairs for the three discrepancies in `## Formalization Notes` |
