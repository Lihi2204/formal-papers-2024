# Report on the 50th Annual USA Mathematical Olympiad (`arXiv:2406.09518v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of all six problems and solutions (including both solutions to Problem 5 and the auxiliary two-variable polynomial lemma in Problem 3) from Bela Bajnok's report on the 50th Annual USA Mathematical Olympiad (2021 USAMO), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

No mathematical discrepancies or statement errors were identified in the compiled text of Bela Bajnok, *Report on the 50th Annual USA Mathematical Olympiad* (`arXiv:2406.09518v1`, `MO_MathMag_09_16.tex`, lines 1–400).

### Standing Geometric & Combinatorial Conventions Made Explicit in Lean 4

- **Problem 1 (`MO_MathMag_09_16.tex`, lines 66–90)**: Outward orientation of the three rectangles `BCC₁B₂`, `CAA₁C₂`, and `ABB₁A₂` on the sides of an acute triangle `ABC` is encoded via strict negative inner product of the outward perpendicular side with the opposite vertex displacement (`inner ℝ (W₂ - X) (Opp - X) < 0`), matching `fig-mo1-jmo2.pdf`.
- **Problem 2 (`MO_MathMag_09_16.tex`, lines 95–148)**: Planar park topology is modeled by a finite 3-regular `SimpleGraph` equipped with a cyclic 3-cycle rotation system at each junction (induced by the counterclockwise order of outgoing rays in a non-crossing planar straight-line embedding, as illustrated in `fig-mo2-statement.pdf` and `fig-mo2-construct.pdf`).
- **Problem 3 (`MO_MathMag_09_16.tex`, lines 153–218)**: The auxiliary polynomial non-vanishing lemma (`MO_MathMag_09_16.tex`, line 203) is stated in the paper over `ℝ` and applied on line 216 to a polynomial evaluated at complex `n`-th roots of unity; in `Problem3.lean`, we prove `twoVar_poly_exists_eval_ne_zero` over an arbitrary integral domain `R` and specialize it both to `ℝ` (`twoVar_real_poly_exists_eval_ne_zero`) and to `ℂ`.
- **Problem 6 (`MO_MathMag_09_16.tex`, lines 339–375)**: As noted in the paper's solution (line 366), referring to the orthocenter of the diagonal-midpoint triangle `△XYZ` implicitly assumes `△XYZ` is nondegenerate (`AffineIndependent ℝ ![X, Y, Z]`), which excludes centrally symmetric hexagons where opposite sides are equal and `X = Y = Z`.

## Source & Attribution

- **Title**: *Report on the 50th Annual USA Mathematical Olympiad*
- **Author(s)**: Bela Bajnok
- **Copyright**: Copyright © 2024 Bela Bajnok (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.09518 (`arXiv:2406.09518v1`); *Mathematics Magazine*, v.95, no. 1, 2022, pp.61–70
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2406.09518v1` (`MO_MathMag_09_16.tex`, compiled lines 1–400, plus accompanying figures `fig-mo1-jmo2.pdf`, `fig-mo2-statement.pdf`, `fig-mo2-construct.pdf`, `fig-mo3-prob.pdf`, `fig-mo3.pdf`, and `fig-mo6.pdf`).

## Formalized Results

| Source Item (`MO_MathMag_09_16.tex`) | Lean Module | Main Declaration(s) |
|:--- |:--- |:--- |
| Problem 1 (lines 66–90) | `Papers.arxiv_2406_09518.Problem1` | `usamo2021_problem1`, `usamo2021_problem1_nonvacuous` |
| Problem 2 (lines 95–148) | `Papers.arxiv_2406_09518.Problem2` | `usamo2021_problem2_upper_bound`, `usamo2021_problem2_achievable` |
| Lemma (line 203) | `Papers.arxiv_2406_09518.Problem3` | `twoVar_poly_exists_eval_ne_zero`, `twoVar_real_poly_exists_eval_ne_zero` |
| Problem 3 (lines 153–218) | `Papers.arxiv_2406_09518.Problem3` | `canClearInNonzeroMoves_of_three_dvd`, `three_dvd_of_canClearInNonzeroMoves`, `usamo2021_problem3` |
| Problem 4 (lines 237–263) | `Papers.arxiv_2406_09518.Problem4` | `hasUniqueDivisorGcd_powerTwoGcdSet`, `card_eq_two_pow_card_primeFactors`, `usamo2021_problem4` |
| Problem 5 (lines 278–331) | `Papers.arxiv_2406_09518.Problem5` | `problem5_solution_one`, `problem5_solution_two`, `usamo2021_problem5` |
| Problem 6 (lines 339–375) | `Papers.arxiv_2406_09518.Problem6` | `usamo2021_problem6_midpoint`, `usamo2021_problem6`, `usamo2021_problem6_nonvacuous` |
