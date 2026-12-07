# Formalization of *Winning Lights Out with Fibonacci* (`arXiv:2409.02946v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All main results and proofs in Crista Arangala, Stephen Bailey, and Kristen Mazur, *Winning Lights Out with Fibonacci* (`arXiv:2409.02946v1`), hold as intended. The formalization records the following minor typographical and domain clarifications from `ArxivVersion1.tex`:

1. **Six-row vs. seven-row prose example for `k = 4` (`ArxivVersion1.tex:85`)**:
   - Following Figure 2 (`5` rows, `4` states, starting state `3 ≡ -1 (mod 4)`), line 85 remarks in prose that adding a sixth row makes the game no longer one-pass solvable. Because `\alpha(4) = 6` and `S_6 = F_6 F_7 = 8 \cdot 13 = 104 = 4 \cdot 26 \equiv 0 \pmod 4`, the `6 × 4` cylindrical board remains one-pass solvable, while adding a seventh row (`i = 7`, `S_7 = -273 \equiv 3 \pmod 4`) yields a non-solvable board (`fourStates_fiveRows_sixRows_solvable_sevenRows_not`).

2. **Two-state residue example (`ArxivVersion1.tex:198`)**:
   - Line 198 states in prose that a two-state board (`k = 2`, `\alpha(2) = 3`) is one-pass solvable if and only if the number of rows `i` is congruent to `0` or `1 (mod 3)`. Since `S_i = (-1)^i F_i F_{i+1}` is even when `3 ∣ i` or `3 ∣ i + 1`, the exact equivalence is `i ≡ 0` or `i ≡ 2 \equiv -1 \pmod 3` (`twoStates_onePassSolvable_iff`; for `i = 1` and `i = 4`, `S_1 = -1` and `S_4 = 15` are odd).

3. **Variable-name typo in the inductive proof of Theorem 4.1 (`ArxivVersion1.tex:171, 173`)**:
   - In the proof of Theorem 4.1 (`S_i = (-1)^i q F_i F_{i+1}`), the induction variable `n` is printed twice as `k` (`F_{k-1}` on line 171 and `F_{k+1} F_{k+2}` on line 173). The theorem statement and algebraic derivation are unaffected and formalized cleanly in `lightSeq_eq_fib`.

4. **Explicit domain bounds made explicit in Lean signatures**:
   - **Number of columns (`n ≥ 3`)**: Sections 2 and 3 (`ArxivVersion1.tex:59, 105`) state that the board has at least three columns (`n ≥ 3`), ensuring each column has two distinct horizontal neighbors in `cycleGraph n` so pressing an entire row adds `3` to each light in that row. This condition (`3 ≤ n`) is stated explicitly in `onePassChasingResult_apply` and `keyFact_onePassSolvable_iff`.
   - **Non-zero uniform initial state (`1 ≤ q ≤ k - 1`) in Theorem 4.4 (`ArxivVersion1.tex:238-239`)**: Section 3 (`ArxivVersion1.tex:102`) establishes the standing assumption `1 ≤ q ≤ k - 1` for the initial light state `k - q`. When `q ≡ 0 (mod k)` (all lights initially off), every row count `i` is trivially one-pass solvable regardless of whether `i ≡ 0` or `-1 (mod \alpha(k))`. Accordingly, `isOnePassSolvable_iff_of_isDomain` and `isOnePassSolvable_iff_of_prime` include `1 ≤ q` and `q ≤ k - 1`.
   - **Positive indices in Cassini's Identity (`ArxivVersion1.tex:144-146`) and Theorem 4.6 (`ArxivVersion1.tex:252-254`)**: Cassini's identity `F_{i-1} F_{i+1} - F_i^2 = (-1)^i` requires `1 ≤ i` to avoid natural-number truncation at `0 - 1 = 0` (`cassini_identity`, alongside the shifted identity `cassini_identity_succ` for all `n : ℕ`). Similarly, Wall's prime-power formula `\alpha(p^s) = p^{s-1} \alpha(p)` requires `1 ≤ s` (`fibRestrictedPeriod_odd_prime_pow`), since `\alpha(p^0) = \alpha(1) = 1` whereas `p^{0-1} \alpha(p) = \alpha(p) > 1`.

## Source & Attribution

- **Title**: *Winning Lights Out with Fibonacci*
- **Author(s)**: Crista Arangala, Stephen Bailey, Kristen Mazur
- **Copyright**: Copyright © 2024 Crista Arangala, Stephen Bailey, Kristen Mazur (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.02946 (`arXiv:2409.02946v1`); arXiv math.HO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, recursive models, identities, theorems, and worked numerical examples in Crista Arangala, Stephen Bailey, and Kristen Mazur, *Winning Lights Out with Fibonacci* (`arXiv:2409.02946v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2409_02946`.

### Formalized Modules

1. **[`Papers/arxiv_2409_02946/CylinderChasing.lean`](Papers/arxiv_2409_02946/CylinderChasing.lean)** (Sections 2 and 3):
   - Models the `m × n` cylindrical Lights Out board as the Cartesian product graph `SimpleGraph.pathGraph m □ SimpleGraph.cycleGraph n` (`cylinderBoard`) with light states in `ZMod k` and neighborhood toggling via `SimpleGraph.neighborhoodPlay`.
   - Defines the uniform initial state `uniformBoard m n k q`, the one-pass row-chasing button sequence `onePassChasingMoves m n k q`, the terminal configuration `onePassChasingResult m n k q`, and `IsOnePassSolvable m n k q`.
   - Defines the row-state recurrence `lightSeq q i` (`S_0 = 0`, `S_1 = -q`, `S_{i+2} = -q - S_i - 3 S_{i+1}`) and verifies Table 1 (`lightSeq_one_table`).
   - Proves the exact row-by-row invariant (`onePassChasingResult_apply`) and **Key Fact** (`keyFact_onePassSolvable_iff`): for `n ≥ 3` columns and `k ≥ 1` light states, an `i`-row cylindrical game starting uniformly at `-q (mod k)` is one-pass solvable if and only if `k ∣ S_i`.
   - Verifies the concrete board examples from Figures 1–2 and Sections 2–3 (`fourStates_fiveRows_sixRows_solvable_sevenRows_not`, `sectionThree_smallBoard_examples`).

2. **[`Papers/arxiv_2409_02946/FibonacciChasing.lean`](Papers/arxiv_2409_02946/FibonacciChasing.lean)** (Section 4, part 1):
   - Proves **Cassini's Identity** (`cassini_identity`): `F_{i-1} F_{i+1} - F_i^2 = (-1)^i` for all `i ≥ 1`.
   - Proves the closed-form identity **Theorem 4.1** (`lightSeq_eq_fib`): `S_i = (-1)^i q F_i F_{i+1}` for all `q : ℤ` and `i : ℕ`.
   - Connects the Fibonacci restricted period `\alpha(k)` (`fibRestrictedPeriod k := LinearRecurrence.pisanoRank 1 1 k`) to divisibility via **Theorem 4.2** (Wall's Theorem 3, `fib_modEq_zero_iff_restrictedPeriod_dvd`): `k ∣ F_i ↔ \alpha(k) ∣ i`.
   - Proves the sufficient condition **Theorem 4.3** (`isOnePassSolvable_of_restrictedPeriod_dvd`): one-pass solvability holds whenever `i ≡ 0 (mod \alpha(k))` or `i ≡ -1 (mod \alpha(k))`.
   - Proves the integral-domain equivalence **Theorem 4.4** (`isOnePassSolvable_iff_of_isDomain`, `isOnePassSolvable_iff_of_prime`): when `ZMod k` is an integral domain and `1 ≤ q ≤ k - 1`, one-pass solvability holds if and only if `i ≡ 0 (mod \alpha(k))` or `i ≡ -1 (mod \alpha(k))`, together with the explicit cases `k = 2` (`twoStates_onePassSolvable_iff`) and `k = 3` (`threeStates_onePassSolvable_iff`).

3. **[`Papers/arxiv_2409_02946/PeriodComputations.lean`](Papers/arxiv_2409_02946/PeriodComputations.lean)** (Section 4, part 2):
   - Proves **Theorem 4.5** (Renault's Theorem 1, `fibRestrictedPeriod_lcm`): `\alpha(\mathrm{lcm}(k_1, k_2)) = \mathrm{lcm}(\alpha(k_1), \alpha(k_2))`.
   - Proves **Theorem 4.6** (Wall's Theorem 5, `fibRestrictedPeriod_odd_prime_pow`): for an odd prime `p` with `\alpha(p^2) ≠ \alpha(p)` and `s ≥ 1`, `\alpha(p^s) = p^{s-1} \alpha(p)`.
   - Proves **Theorem 4.7** (Renault's Theorem 2, `fibRestrictedPeriod_two_pow`): for `s ≥ 3`, `\alpha(2^s) = 2^{s-3} \alpha(4) = 2^{s-3} \cdot 6`.
   - Proves `\alpha(5^s) = 5^s` (`fibRestrictedPeriod_five_pow`) and **Theorem 4.8** for `5^s` light states (`isOnePassSolvable_five_pow`): a cylindrical board with `i` rows, `n ≥ 3` columns, and `5^s` states is one-pass solvable whenever `i ≡ 0 (mod 5^s)` or `i ≡ -1 (mod 5^s)`.
   - Proves the prime-power LCM decomposition (`fibRestrictedPeriod_eq_lcm_primeFactors`) and the worked examples `k = 12` (`twelveStates_onePassSolvable_of_modEq`) and `k = 1200` (`twelveHundredStates_onePassSolvable_of_modEq`).

4. **[`Papers/arxiv_2409_02946.lean`](Papers/arxiv_2409_02946/)**:
   - Public export root importing all three modules.
