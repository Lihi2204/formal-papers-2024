# Formalization of `arXiv:2408.08472v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Jonathan Jedwab and Thomas Pender, *Two constructions of quaternary Legendre pairs of even length* (`main.tex`, `arXiv:2408.08472v2`), verified under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## Formalization Notes

### 1. Length `4` Listed Under Theorem 3 in Section 5

1. **Source location**: `main.tex`, Section 5 (`sec:open`), `lines 1229–1232`:
   > Theorem 3 provides a quaternary Legendre pair for each of these even lengths at most 100:
   > `4, 6, 10, 14, 26, 38, 62, 74, 82.`

2. **Mathematical explanation**: Theorem 3 (`thm:main2`, `lines 191–194`) produces a quaternary Legendre pair of length $2p$ for every **odd prime** $p$ for which $2p - 1$ is a prime power. Setting $2p = 4$ forces $p = 2$, which is even (not an odd prime), and $2p - 1 = 3 \equiv 3 \pmod{4}$ (for which the Goethals–Seidel construction fails, as noted in Remark (i) at `lines 968–979`). Length `4` is instead produced by Theorem 2(ii) (`thm:main1`) with $q = 9 = 3^2$, $(q - 1)/2 = 4$ (see Table 1, `lines 507–508`).

3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2408_08472.erratum_four_not_from_thm_main2` (`Papers/arxiv-2408.08472/OpenCases.lean`):
     ```lean
     theorem erratum_four_not_from_thm_main2 :
         ¬ ∃ p : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ IsPrimePow (2 * p - 1) ∧ 2 * p = 4
     ```
   - `Papers.arxiv_2408_08472.gs_remark_failure_of_mod_four_eq_three` (`Papers/arxiv-2408.08472/GoethalsSeidel.lean`) also formalizes the structural failure of the Goethals–Seidel construction for prime powers $q \equiv 3 \pmod{4}$ (such as $q = 3$).

4. **Formalized statement**:
   - `Papers.arxiv_2408_08472.thm2CoveredEvenLengths` (`Papers/arxiv-2408.08472/OpenCases.lean`) records the exact `8` even lengths `[6, 10, 14, 26, 38, 62, 74, 82]` at most `100` produced by Theorem 3, and `Papers.arxiv_2408_08472.thm2CoveredEvenLengths_exists` proves existence for all `8` lengths via `thm_main2`.
   - `Papers.arxiv_2408_08472.four_covered_by_thm_main1` (`Papers/arxiv-2408.08472/OpenCases.lean`) proves existence of a quaternary Legendre pair of length `4` via `thm_main1_part2` at $q = 9 = 3^2$.

## Source & Attribution

- **Title**: *Two constructions of quaternary Legendre pairs of even length*
- **Author(s)**: Jonathan Jedwab, Thomas Pender
- **Copyright**: Copyright © 2025 Jonathan Jedwab, Thomas Pender (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.08472 (`arXiv:2408.08472v2`); DOI: https://doi.org/10.5070/c65265417; Combinatorial Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

### Reusable Library Infrastructure (`PaperLib.Combinatorics.LegendrePair.*`)

- [`PaperLib/Combinatorics/LegendrePair/Defs.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/LegendrePair/Defs.lean): binary, ternary, quaternary, and symmetric sequences on `Fin N`, periodic cross-correlation and autocorrelation, complementary pairs, Legendre pairs, amicable sets, Fletcher–Gysin–Seberry odd-length obstruction, Kotsireas–Winterhof row-sum normalizations and conjecture (`Combinatorics.KotsireasWinterhofConjecture`), inverse Gray map (`Combinatorics.grayPairSeq`), Krone–Sarwate correlation identity, and Gray-map characterization of quaternary Legendre pairs.
- [`PaperLib/Combinatorics/LegendrePair/Hadamard.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/LegendrePair/Hadamard.lean): binary and quaternary Hadamard matrices (`Combinatorics.IsBinaryHadamard`, `Combinatorics.IsQuaternaryHadamard`), Paley and Turyn Hadamard conjectures, Sylvester doubling, and the Kotsireas–Winterhof Hadamard constructions from quaternary Legendre pairs.

### Paper Formalization (`Papers.arxiv_2408_08472`)

All paper-specific declarations live inside `namespace Papers.arxiv_2408_08472`:

| Source Section / Label | Lean Module | Key Declarations |
|---|---|---|
| Section 2 (`sec: background`, `eq:chidefn`, `prop:chiprops`, `ex: quaternary legendre pair`, `ob:symamic`, Remarks `(i)`–`(ii)`) | [`Papers/arxiv-2408.08472/Background.lean`](Papers/arxiv_2408_08472/Background.lean) | `quadCharC`, `prop_chiprops_sum`, `prop_chiprops_mul_add`, `prop_chiprops_neg_one`, `ex_quaternary_legendre_pair`, `ob_symamic`, `sec2_remark_odd_binary_length_and_sum`, `sec2_remark_even_quaternary_sum` |
| Section 3 & Theorem 2 (`sec: first construction`, `thm:main1`, `table: main1`) | [`Papers/arxiv-2408.08472/FirstConstruction.lean`](Papers/arxiv_2408_08472/FirstConstruction.lean) | `firstConstSeqA`, `firstConstSeqB`, `isLegendrePair_firstConstSeq`, `thm_main1_part1`, `thm_main1_part2`, `thm_main1`, `table_main1_isLegendrePair` (all `13` lengths `≤ 40`) |
| Section 4.2 (`subsec:gs`, `res:gs`, `ex: GS sequences`, Remark `(i)`) | [`Papers/arxiv-2408.08472/GoethalsSeidelMatrices.lean`](Papers/arxiv_2408_08472/GoethalsSeidelMatrices.lean), [`Papers/arxiv-2408.08472/GoethalsSeidel.lean`](Papers/arxiv_2408_08472/GoethalsSeidel.lean) | `gsMatV`, `gsMatW`, `gsMatV_zpow`, `gsMatV_zpow_mul_gsMatW`, `gs_no2scalar_of_mod_four_eq_one`, `gs_remark_failure_of_mod_four_eq_three`, `gsSeqA`, `gsSeqB`, `res_gs_of_isPrimePow`, `ex_gs_sequences` (`q = 25`, length `13`) |
| Section 4.1, 4.3 & Theorem 3 (`sec: second construction`, `prop:gray`, `ex: amicable set`, `prop:W1`, `ex: lemma one`, `prop:W2`, `thm:main2`, `ex: lemma two`, `eqn:compression`, `table: main2`) | [`Papers/arxiv-2408.08472/SecondConstruction.lean`](Papers/arxiv_2408_08472/SecondConstruction.lean) | `prop_gray`, `ex_amicable_set`, `whitemanSeqW`, `whitemanSeqX`, `prop_W1`, `ex_lemma_one`, `whitemanSeqY`, `prop_W2`, `thm_main2`, `ex_lemma_two`, `thm_main2_compression`, `table_main2_isLegendrePair` (all `5` lengths `≤ 40`) |
| Section 5 (`sec:open`) & Formalization note | [`Papers/arxiv-2408.08472/OpenCases.lean`](Papers/arxiv_2408_08472/OpenCases.lean), `## Formalization Notes` | `thm1CoveredEvenLengths_exists` (`28` lengths), `thm2CoveredEvenLengths_exists` (`8` lengths), `erratum_four_not_from_thm_main2`, `four_covered_by_thm_main1`, `evenLengthsLe100_partition`, `openEvenLengthsLe100_disjoint`, `openEvenLengthsLe100_not_covered_by_thm1_or_thm2` (`14` open lengths `≤ 100`) |
| Module Export | [`Papers/arxiv-2408.08472.lean`](Papers/arxiv_2408_08472/) | Exports all six paper formalization modules |
