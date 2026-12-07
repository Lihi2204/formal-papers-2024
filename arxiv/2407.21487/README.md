# Formalization of `arXiv:2407.21487`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Christian Hercher
and Karl Fegert, *Triangular Numbers With a Single Repeated Digit*
(`main.tex`), establishing via elementary modular arithmetic,
`p`-adic Hensel lifting, and generalized Pell equations that the only positive-index triangular
numbers whose base-`10` representation consists of a single repeated digit are `1`, `3`, `6`, `55`,
`66`, and `666` (`T_1`, `T_2`, `T_3`, `T_10`, `T_11`, and `T_36`).

## Formalization Notes

All references below are to the compiled text of `main.tex`
(`arXiv:2407.21487v2`, submitted `2024-11-04`, updated `2025-06-03`, *Journal of Integer Sequences*,
Article 25.2.1, 2025).

1. **Section 2, `d = 3` exceptional triangular index (`main.tex:82`, `arXiv:2407.21487v2`)**
   - *Source statement*: "it can be concluded that $d = 8$ can be excluded and $d = 3$ as well,
     except for $T_3$."
   - *Discrepancy*: $T_3 = 6$ (which is a single-digit repdigit for $d = 6$, not $d = 3$), whereas
     the unique triangular number with repeated decimal digit $d = 3$ is $T_2 = 3$ (correctly noted in
     the $d = 3$ bullet at `main.tex:73`).
   - *Lean witness*: `Papers.arxiv_2407_21487.not_triangular_repdigit_d_three_at_three`
     (`Papers/arxiv_2407_21487/Classification.lean`) proves
     `∀ i : ℕ, 1 ≤ i → Papers.arxiv_2407_21487.polygonalNumber 3 3 ≠ 3 * Nat.repunit 10 i`
     together with `Papers.arxiv_2407_21487.polygonalNumber 3 2 = 3 * Nat.repunit 10 1`.
   - *Amended statement*: `Papers.arxiv_2407_21487.triangular_repdigit_d_three_iff`
     (`Papers/arxiv_2407_21487/Reduction.lean`) proves for all `1 ≤ i` and `1 ≤ k` that
     `Papers.arxiv_2407_21487.polygonalNumber 3 k = 3 * Nat.repunit 10 i ↔ k = 2 ∧ i = 1`.

2. **Section 3, `d = 5`, Case A lower bound on `r` (`main.tex:135–144`, `arXiv:2407.21487v2`)**
   - *Source statement*: Assumes a solution `(p, i)` with `i = 2r` and writes
     "with $x = 3p$ und $y = 2 \cdot 10^r$, $r \geq 1$. Hence, $y$ has to satisfy the congruences
     $y \equiv 0 \pmod{8}$ and $y \not\equiv 0 \pmod{7}$ ... so $y \neq 2 \cdot 10^r$."
   - *Discrepancy*: At `r = 1` (`i = 2`), `y = 2 * 10^1 = 20 ≡ 4 ≢ 0 (mod 8)`, and `(p, r) = (21, 1)`
     produces the genuine solution `(x, y) = (63, 20)` to $x^2 - 10y^2 = -31$, corresponding to the
     valid repdigit solution $T_{10} = 55 = 5 \cdot (10^2 - 1) / 9$. Both $y \equiv 0 \pmod{8}$ and
     $y \neq 2 \cdot 10^r$ hold only for $r \ge 2$ ($i \ge 4$).
   - *Lean counterexample*: `Papers.arxiv_2407_21487.d_five_case_a_r_one_counterexample`
     (`Papers/arxiv_2407_21487/Classification.lean`) verifies `1 ≤ 1`,
     `¬ ((2 * (10 : ℤ) ^ 1) ≡ 0 [ZMOD 8])`, `(21 : ℤ) ^ 2 = (triangularRepdigitD 5 (2 * 1) : ℤ)`,
     `Pell.IsGenPellSolution 10 (-31) (3 * 21) (2 * 10 ^ 1)`, and
     `Papers.arxiv_2407_21487.polygonalNumber 3 10 = 5 * Nat.repunit 10 2`.
   - *Amended statement*: `Papers.arxiv_2407_21487.no_triangular_repdigit_d_five_even_ge_four` (adding
     `2 ≤ r`) and `Papers.arxiv_2407_21487.triangular_repdigit_d_five_iff`
     (`Papers/arxiv_2407_21487/PellCases.lean`), characterizing `(k, i) = (10, 2)` as the unique
     solution for `d = 5`.

3. **Section 3, `d = 6`, Case A coordinate substitution (`main.tex:158–162`, `arXiv:2407.21487v2`)**
   - *Source statement*: For $i = 2r$, reduces $3p^2 - (4 \cdot 10^r)^2 = -13$ to $x^2 - 3y^2 = 13$
     "with the additional requirement of $x = 4 \cdot 10^r$, $y = 3p$, and $r \geq 2$."
   - *Discrepancy*: Dividing $9p^2 - 3(4^2 \cdot 10^i) = -39$ by $3$ yields
     $(4 \cdot 10^r)^2 - 3p^2 = 13$, so the second coordinate is $y = p$ rather than $y = 3p$.
   - *Lean counterexamples*: `Papers.arxiv_2407_21487.not_isGenPellSolution_three_13_at_twentyThree`
     (`Papers/arxiv_2407_21487/PellCases.lean`) exhibits `23^2 = D(6, 2)` at `r = 1` where
     `(40, 23)` solves $x^2 - 3y^2 = 13$ and `(40, 69)` does not;
     `Papers.arxiv_2407_21487.not_isGenPellSolution_three_13_mul_three`
     (`Papers/arxiv_2407_21487/Classification.lean`) proves universally that for every `p ≥ 1` and
     `r : ℕ` with `p^2 = D(6, 2r)`, `(4 * 10^r, p)` solves $x^2 - 3y^2 = 13$ while
     `(4 * 10^r, 3 * p)` never does.
   - *Amended statement*: `Papers.arxiv_2407_21487.sq_eq_triangularRepdigitD_six_even_iff`
     (`Papers/arxiv_2407_21487/PellCases.lean`), proving
     `(p : ℤ) ^ 2 = (triangularRepdigitD 6 (2 * r) : ℤ) ↔ Pell.IsGenPellSolution 3 13 (4 * 10 ^ r) p`.

4. **Section 3, `d = 6`, Case B modular equivalence (`main.tex:170`, `arXiv:2407.21487v2`)**
   - *Source statement*: Along both orbits `(9, 2)` and `(21, 4)` of $x^2 - 30y^2 = -39$, writes
     "$y_i \equiv 0 \pmod{64} \iff y_i \equiv 3 \pmod{31}$."
   - *Discrepancy*: Only the forward implication $y_n \equiv 0 \pmod{64} \implies y_n \equiv 3
     \pmod{31}$ holds along both orbits (which suffices for the contradiction). The converse fails
     on both orbits, for example at $n = 3$ on the `(21, 4)` orbit where $Y_3 = 41450 \equiv 3
     \pmod{31}$ while $41450 \equiv 42 \not\equiv 0 \pmod{64}$ (and at $n = 28$ on the `(9, 2)`
     orbit).
   - *Lean counterexample*: `Papers.arxiv_2407_21487.genPell_thirty_neg39_mod_31_not_mod_64_at_three`
     (`Papers/arxiv_2407_21487/PellCases.lean`) proves `Pell.genPellY 30 11 2 21 4 3 ≡ 3 [ZMOD 31]`
     and `¬ (Pell.genPellY 30 11 2 21 4 3 ≡ 0 [ZMOD 64])`.
   - *Amended statement*: `Papers.arxiv_2407_21487.genPell_thirty_neg39_mod_31_of_mod_64`
     (`Papers/arxiv_2407_21487/PellCases.lean`), proving
     `Pell.genPellY 30 11 2 x₀ y₀ n ≡ 0 [ZMOD 64] → Pell.genPellY 30 11 2 x₀ y₀ n ≡ 3 [ZMOD 31]`
     for `(x₀, y₀) ∈ {(9, 2), (21, 4)}`.

## Source & Attribution

- **Title**: *Triangular Numbers With a Single Repeated Digit*
- **Author(s)**: Christian Hercher, Karl Fegert
- **Copyright**: Copyright © 2024 Christian Hercher, Karl Fegert (retained by the original
  author(s) under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2407.21487](https://arxiv.org/abs/2407.21487)
  (`arXiv:2407.21487v2`, submitted `2024-11-04`, updated `2025-06-03`); Journal reference: *Journal of Integer
  Sequences*, Article 25.2.1, 2025.
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
  ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its
  disclaimer of warranties and limitation of liability (Section 5 of
  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2407.21487.lean` and
  `Papers/arxiv-2407.21487/*.lean`) and accompanying `README.md` files are an
  AI-generated modified, adapted work translating the informal definitions, equations, and proofs
  from the source preprint into Lean 4 (with four compiled-source statement discrepancies
  documented in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or
  affiliation with, the original authors, copyright holders, or publisher.

## Upstream Dependencies

- `Mathlib`: `Mathlib.NumberTheory.Padics.PadicIntegers`,
  `Mathlib.NumberTheory.Padics.Hensel`, `Mathlib.NumberTheory.Padics.RingHoms`,
  `Mathlib.Data.Nat.Digits.Lemmas`.
- `PaperLib`:
  - `PaperLib.Data.Nat.Repdigit` (`Nat.repunit`, `Nat.IsRepdigit`, positional-digit and
    repeated-block bridges)
  - `PaperLib.NumberTheory.Zsqrtd.GeneralizedPell` (`Pell.IsGenPellSolution`,
    `Pell.genPellX`, `Pell.genPellY`, fundamental-domain descent, and modular periodicity)

## Module Summary

| Module | Role |
|:--- |:--- |
| [`Papers/arxiv-2407.21487.lean`](Papers/arxiv_2407_21487/) | Umbrella module re-exporting all submodules |
| [`Defs.lean`](Papers/arxiv_2407_21487/Defs.lean) | `triangularRepdigitD`, square-completion equivalence, `IsRepdigit 10` bridge, six known solutions |
| [`Reduction.lean`](Papers/arxiv_2407_21487/Reduction.lean) | Mod-`10` (`d ∈ {2,4,7,9}`) and mod-`100` (`d ∈ {3,8}`) elimination, `8072917 ^ 2` counterexample, `ℤ_[2]`/`ℤ_[5]` Hensel lifting |
| [`PellCases.lean`](Papers/arxiv_2407_21487/PellCases.lean) | Generalized Pell orbit classification and modular periodicity elimination for `d = 1`, `d = 5`, `d = 6` |
| [`Classification.lean`](Papers/arxiv_2407_21487/Classification.lean) | Table 1, small candidates, discrepancy witnesses, main classification theorem, two-digit block Remark |

## Source Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) | Status |
|:--- |:--- |:--- |
| Abstract & Sec. 1, Sec. 3 main theorem (lines 48–54, 175) | `polygonalNumber_three_eq_mul_repunit_iff`, `triangular_eq_mul_div_iff`, `isRepdigit_ten_polygonalNumber_three_iff_mem`, `triangular_isRepdigit_ten_iff_mem`, `triangular_digits_ten_const_iff_mem` (`Classification.lean`) | Faithful |
| Sec. 2 square completion & `D(d, i)` (lines 60–66) | `triangularRepdigitD`, `polygonalNumber_three_eq_mul_repunit_iff_sq`, `triangular_eq_mul_div_iff_sq`, `exists_pos_polygonalNumber_three_eq_mul_repunit_iff_isSquare` (`Defs.lean`) | Faithful |
| Sec. 2 mod-`10` elimination `d ∈ {2,4,7,9}` (line 68) | `not_isSquare_zmod_ten_three_or_seven`, `not_isSquare_triangularRepdigitD_of_mem`, `no_triangular_repdigit_of_mem_two_four_seven_nine` (`Reduction.lean`) | Faithful |
| Sec. 2 digit expansions & small values (lines 70–80) | `digits_triangularRepdigitD_{one,three,five,six,eight}` (`Reduction.lean`), `triangularRepdigitD_small_values` (`Classification.lean`) | Faithful |
| Sec. 2 `d = 3`, `d = 8` mod-`100` elimination (lines 73, 79, 82) | `triangular_repdigit_d_three_iff`, `no_triangular_repdigit_d_eight` (`Reduction.lean`), `not_triangular_repdigit_d_three_at_three` (`Classification.lean`) | `d = 8` faithful; `d = 3` (`T_3` vs `T_2`) repaired (`## Formalization Notes`) |
| Sec. 2 Ballew–Weger refutation & Hensel lift (lines 84–86) | `ballew_weger_counterexample`, `exists_padicInt_two_nine_mul_sq_eq_one_of_mod_eight`, `exists_padicInt_five_nine_mul_sq_eq_one_of_mod_five`, `exists_sq_modEq_triangularRepdigitD_one` (`Reduction.lean`) | Faithful |
| Sec. 3, `d = 1` Cases A & B, Table 1 (lines 90–131) | `sq_eq_triangularRepdigitD_one_iff`, `genPell_two_one_*`, `genPell_twenty_one_*`, `triangular_repdigit_d_one_iff` (`PellCases.lean`), `table_one_residues` (`Classification.lean`) | Faithful |
| Sec. 3, `d = 5` Cases A & B (lines 133–151) | `sq_eq_triangularRepdigitD_five_even_iff`, `genPell_ten_neg31_*`, `no_triangular_repdigit_d_five_even_ge_four`, `no_triangular_repdigit_d_five_odd`, `triangular_repdigit_d_five_iff` (`PellCases.lean`), `d_five_case_a_r_one_counterexample` (`Classification.lean`) | Case B faithful; Case A (`r ≥ 1` vs `r ≥ 2`) repaired (`## Formalization Notes`) |
| Sec. 3, `d = 6` Case A (`x^2 - 3y^2 = 13`, lines 158–162) | `sq_eq_triangularRepdigitD_six_even_iff`, `not_isGenPellSolution_three_13_at_twentyThree`, `genPell_three_13_*`, `no_triangular_repdigit_d_six_even_ge_four` (`PellCases.lean`), `not_isGenPellSolution_three_13_mul_three` (`Classification.lean`) | Repaired (`y = p` vs `y = 3p`, `## Formalization Notes`) |
| Sec. 3, `d = 6` Case B (`x^2 - 30y^2 = -39`, lines 164–173) | `sq_eq_triangularRepdigitD_six_odd_iff`, `genPell_thirty_neg39_*`, `no_triangular_repdigit_d_six_odd_ge_five`, `triangular_repdigit_d_six_iff` (`PellCases.lean`), `genPell_thirty_neg39_small_candidates` (`Classification.lean`) | Repaired (`→` vs `↔`, `## Formalization Notes`) |
| Sec. 3 Remark on two-digit repeated blocks (lines 177–186) | `polygonalNumber_three_eq_mul_repunit_100_iff_*`, `triangular_eq_mul_div_99_iff_sq`, `digits_ten_mul_repunit_100`, `kafle_luca_togbe_two_digit_block_witnesses` (`Classification.lean`) | Faithful |

## Verification

Run from the repository root:

```bash
lake build \
  PaperLib.Data.Nat.Repdigit PaperLib.NumberTheory.Zsqrtd.GeneralizedPell
lake exe runLinter --no-build \
  'Papers.arxiv_2407_21487.Defs' \
  'Papers.arxiv_2407_21487.Reduction' \
  'Papers.arxiv_2407_21487.PellCases' \
  'Papers.arxiv_2407_21487.Classification' \
  PaperLib.Data.Nat.Repdigit PaperLib.NumberTheory.Zsqrtd.GeneralizedPell
lake exe axioms --module 'Papers.arxiv_2407_21487' \
  --module PaperLib.Data.Nat.Repdigit \
  --module PaperLib.NumberTheory.Zsqrtd.GeneralizedPell
lake exe module-system PaperLib
```
