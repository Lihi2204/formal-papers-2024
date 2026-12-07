# Proportion of `p`-adic Polynomials Which Are Irreducible (`arXiv:2408.10534`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Isaac Rajagopal, *"Proportion of p-adic Polynomials Which Are Irreducible"* (`arXiv:2408.10534`, compiled source `new.tex`), verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

None.

### Typographical Notes on `new.tex`

1. **Display `(2)` in `Lemma \ref{lemmaSrThesis}` (`new.tex`, line 175)**: The displayed formula for $\nu'(n)$ prints $q^d$ inside the Möbius sum where the prime $p$ is intended ($p^d$), as reflected in the proof immediately following (`\nu'(n) = \frac{1}{p}\nu(n)` combined with display `(1)`) and in all applications in Sections 3 and 4. The Lean statements `lemmaSrThesis_int` and `lemmaSrThesis` use `(p : ℤ) ^ d` and `(p : ℝ) ^ d`.
2. **Trace-elimination prose in Section 4 (`new.tex`, line 268)**: The introductory paragraph of Section 4 writes *"monic polynomials with no $x^4$ term"* where *"no $x^3$ term"* is intended (eliminating the subleading trace term via `Corollary \ref{lemmatrace}`, as used throughout the remainder of Section 4). The formalization eliminates the `X ^ 3` coefficient (`tracelessMonicOfCoeff 4 c`).

## Source & Attribution

- **Title**: *The Proportion of Irreducible p-adic Polynomials*
- **Author(s)**: Isaac Rajagopal
- **Copyright**: Copyright © 2025 Isaac Rajagopal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.10534 (`arXiv:2408.10534v2`); Rose-Hulman Undergraduate Mathematics Journal: Vol. 25: Iss. 2, Article 6. Available at: https://scholar.rose-hulman.edu/rhumj/vol25/iss2/6
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all 15 formalizable compiled statements (3 theorems, 5 lemmas, 1 corollary, and 6 appendix claims) in `new.tex` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Preliminary Results (`Section \ref{sectionpreliminary}`)**:
   - Normalized Borel probability Haar measures `padicIntHaar p` on `ℤ_[p]` and `padicIntPiHaar p n` on `Fin n → ℤ_[p]`, identifying monic degree-`n` polynomials with lower coefficient tuples via `TauCeti.Polynomial.monicOfCoeff`.
   - Quantitative and asymptotic estimate `I = 1 / n + O(p ^ (-n / 2))` as `n → ∞` over integers coprime to `p` (`theoremapprox_bound`, `theoremapprox`).
   - Shift invariance of irreducibility and Borel Haar measure under `f(X) ↦ f(X + a)` (`lemmaMap`), elimination of the `X ^ (n - 1)` trace coefficient when `Nat.Coprime n p` (`lemmatrace`), and the Möbius inversion formula for traceless monic irreducible degree-`n` polynomials over `ZMod p` (`lemmaSrThesis_int`, `lemmaSrThesis`).
   - Reduction of the irreducible proportion outside the Newton diagonal region `aboveNewtonDiagonalSet p n` (`lemmaS_traceless`, `lemmaS`), together with the single-slope Newton polygon root-valuation and irreducibility criteria (`spectralNorm_root_pow_eq_of_single_slope`, `irreducible_of_single_slope_coprime`).
2. **Prime Degree Polynomials (`Section \ref{sectionprimes}`)**:
   - Vieta root-norm inequality `‖(f.coeff i : ℚ_[p])‖ ^ n ≤ ‖(f.coeff 0 : ℚ_[p])‖ ^ (n - i)` for irreducible monic `f : ℤ_[p][X]` (`norm_coeff_pow_le_of_irreducible`).
   - Exact rational-function formula for the irreducible proportion `irreducibleMonicProportion p r` for any prime `r ≠ p` (`theoremprimes`), and its quadratic specialization `(p + 2) / (2 * (p + 1))` at `r = 2`, `p ≠ 2` (`theoremprimes_quadratic`).
3. **Quartic Polynomials (`Section \ref{sectionquartics}` & `Appendix \ref{appendix}`)**:
   - Difference-of-squares parameterizations, Hensel Form 1 reducibility criteria (`claim1`, `claim3_case1`, `claim3_case2`, `claim3`), modular coefficient uniqueness (`claim2`, `claim4_part1`, `claim4_part2`, `claim5_part1`, `claim5_part2`, `claim6_part1`, `claim6_part2`), and quadratic-square residue counts over `ZMod (p ^ m)`.
   - Exact conditional irreducible proportion `(2 * p ^ 2 + 1) / (2 * (p ^ 2 + 1))` in the inert double-quadratic congruence class (`lemmaDoubleQUadratics_traceless`, `lemmaDoubleQUadratics`).
   - Exact conditional irreducible proportion `(p ^ 2 + 3 * p + 1) / (2 * p * (p + 1))` in the slope-`-1 / 2` Newton polygon locus (`lemmaSlope0_5`, `lemmaSlope0_5_alt`).
   - Exact quartic irreducible proportion formula for odd primes `p ≠ 2` (`theoremquartics`).

Illustrative numerical tables for `p = 5` (`Table \ref{tablecubics}` and `Table \ref{tabledoublequadratics}`) are expository examples rather than theorem statements. Similarly, open questions and future directions mentioned in remarks (`new.tex`, lines 101 and 260, regarding the cases `r = p` and `p = 2`) are not claimed as theorems in the source paper and are outside the scope of this formalization.

## Module Structure

| Module | Source Section / Labels | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2408_10534.lean` | Umbrella export | Re-exports all formalization modules |
| `Papers/arxiv_2408_10534/HaarMeasure.lean` | `\S 2` (`lemmaMap`, `lemmatrace`, `lemmaSrThesis`) | `padicIntHaar`, `padicIntPiHaar`, `irreducibleMonicProportion`, `lemmaMap`, `lemmatrace`, `lemmaSrThesis` |
| `Papers/arxiv_2408_10534/HenselBridges.lean` | `\S 2` (Hensel Forms 1 & 2) | `not_irreducible_of_map_toZMod_eq_mul_isCoprime`, `not_irreducible_of_congr_root` |
| `Papers/arxiv_2408_10534/PreliminaryBounds.lean` | `\S 2` (`theoremapprox`, `lemmaS`) | `theoremapprox_bound`, `theoremapprox`, `lemmaS_traceless`, `lemmaS`, `spectralNorm_root_pow_eq_of_single_slope`, `irreducible_of_single_slope_coprime`, `quartic_slopeHalf_factorization` |
| `Papers/arxiv_2408_10534/PrimeDegree.lean` | `\S 3` (`theoremprimes`) | `norm_coeff_pow_le_of_irreducible`, `theoremprimes`, `theoremprimes_quadratic` |
| `Papers/arxiv_2408_10534/QuarticHenselClaims.lean` | `\S 4` & Appendix A (`claim1`–`claim6`) | `quarticDoubleQuadPoly`, `quarticDiffSqPoly`, `claim1`, `claim2`, `claim3`, `claim4_part1`, `claim4_part2`, `claim5_part1`, `claim5_part2`, `claim6_part1`, `claim6_part2`, `card_image_linear_sq` |
| `Papers/arxiv_2408_10534/DoubleQuadratics.lean` | `\S 4` (`lemmaDoubleQUadratics`) | `doubleQuadTracelessSet`, `doubleQuadSet`, `lemmaDoubleQUadratics_traceless`, `lemmaDoubleQUadratics` |
| `Papers/arxiv_2408_10534/SlopeHalfCounting.lean` | `\S 4` (`lemmaSlope0.5` counting) | `ambigSlopeFinset`, `case1Finset`, `case2Finset` and exact residue-class counts |
| `Papers/arxiv_2408_10534/SlopeHalfAmbiguous.lean` | `\S 4` (`lemmaSlope0.5` congruences) | `ambigSlopeSet` and `p`-adic congruence characterizations |
| `Papers/arxiv_2408_10534/SlopeHalfQuartics.lean` | `\S 4` (`lemmaSlope0.5`) | `slopeHalfQuarticSet`, `lemmaSlope0_5`, `lemmaSlope0_5_alt` |
| `Papers/arxiv_2408_10534/QuarticTheorem.lean` | `\S 4` (`theoremquartics`) | `theoremquartics` |
