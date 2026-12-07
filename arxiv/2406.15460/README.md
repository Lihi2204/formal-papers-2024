# Engaging Students Through Math Competitions (`arXiv:2406.15460v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`) of the mathematical problems, constructions, and proofs presented in Béla Bajnok's expository article *"Engaging Students Through Math Competitions"*.

## Formalization Notes

1. **Omitted clearing-multiplicity coefficients in $C(x, y)$ and $R(x, y)$ (`main.tex`, `arXiv:2406.15460v1`, lines 286–291)**
   - **Note**: In the polynomial-method proof for the $4 \times 4$ board (lines 286–291), the text introduces the move counts $t_{i,j}$ (number of times a tromino with lower-left corner $(i, j)$ is added), $c_i$ (number of times the $i$-th column is cleared), and $r_j$ (number of times the $j$-th row is cleared), and states that a procedure ending in an empty board satisfies
     $$T(x, y) - C(x, y) - R(x, y) = 0.$$
     However, the displayed definitions on lines 290–291 omit the multiplicity factors $c_i$ and $r_j$, writing
     $$C(x, y) = \sum_{i=0}^3 x^i (1 + y + y^2 + y^3), \qquad R(x, y) = \sum_{j=0}^3 y^j (1 + x + x^2 + x^3)$$
     instead of
     $$C(x, y) = \sum_{i=0}^3 c_i x^i (1 + y + y^2 + y^3), \qquad R(x, y) = \sum_{j=0}^3 r_j y^j (1 + x + x^2 + x^3).$$
     Because each clearance of column $i$ removes $\sum_{j=0}^{n-1} x^i y^j$ and each clearance of row $j$ removes $\sum_{i=0}^{n-1} x^i y^j$, the unweighted expressions correspond to clearing every column and every row once ($c_i = r_j = 1$ for all $i, j$) rather than tracking an arbitrary move sequence. Notice that the subsequent evaluation step on $D = \{-1, \mathrm{i}, -\mathrm{i}\}$ is unaffected once $c_i$ and $r_j$ are included, since $1 + z + z^2 + z^3 = 0$ for all $z \in D$.
   - **Formal counterexamples (`Papers/arxiv_2406_15460/Errata.lean`)**:
     - `errata_four_single_move_counterexample`: on the $4 \times 4$ board, placing a single tromino at $(0, 0)$ legally reaches `B₁ = trominoCells 4 0 0` from the empty board and satisfies the multiplicity-weighted invariant `boardPoly ℂ 4 B₁ = trominoPoly ℂ 4 moves - colClearPoly ℂ 4 moves - rowClearPoly ℂ 4 moves`, whereas replacing `colClearPoly` and `rowClearPoly` by the unweighted printed sums `printedColClearPoly ℂ 4` and `printedRowClearPoly ℂ 4` gives a false equality (evaluating at `(1, 1)` yields `3 ≠ -29`).
     - `errata_three_empty_board_counterexample`: on the $3 \times 3$ board, the six-move empty-board clearing sequence `figure3Moves` ($t_{0,0} = t_{1,1} = t_{0,1} = 1$, $r_1 = 1$, $c_0 = c_1 = 1$, and all other counts $0$) satisfies `trominoPoly ℂ 3 figure3Moves - colClearPoly ℂ 3 figure3Moves - rowClearPoly ℂ 3 figure3Moves = 0`, whereas the unweighted difference `trominoPoly ℂ 3 figure3Moves - printedColClearPoly ℂ 3 - printedRowClearPoly ℂ 3` is nonzero (evaluating at `(1, 1)` yields `-9 ≠ 0`).
   - **Amended formalization**: `Papers/arxiv_2406_15460/TrominoGame.lean` defines `colClearPoly` and `rowClearPoly` with the explicit multiplicities `colClearCount moves i` ($c_i$) and `rowClearCount moves j` ($r_j$), and proves the exact invariant `boardPoly_reachable` as well as the empty-board identity `trominoPoly_eq_clearPolys_of_empty`.

## Source & Attribution

- **Title**: *Engaging Students Through Math Competitions*
- **Author(s)**: Bela Bajnok
- **Copyright**: Copyright © 2024 Bela Bajnok (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.15460 (`arXiv:2406.15460v1`); Notices of the AMS, v.71 (2024), no.1, pp.35--37
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

The article (`main.tex`, `arXiv:2406.15460v1`) combines expository commentary on the American Mathematics Competitions (AMC 8, AIME, and USAMO) with three concrete mathematical problems and solutions. All formalizable mathematical claims and proofs in the compiled source are formalized unconditionally under standard Lean axioms:

1. **2022 AMC 8 Problem 25 (Four Leaves and a Cricket)** — `main.tex`, lines 68–80, Figure 1 (`RicardoCricket.pdf`):
   - A cricket hops among four leaves, moving uniformly at random to one of the other three leaves at each turn.
   - Formalized both as a discrete-time Markov chain (`PMF`) over any 4-element leaf set (`cricketStep`, `cricketWalk`, `returnProb_succ`, `returnProb_eq`, `amc8_cricket_four_hops`) and via combinatorial enumeration of valid 4-hop trajectories (`hopTrajectories_card`, `hopTrajectories_four_return_prob`, `cricketWalk_fin_four_eq_card_div`), proving that the 4-step return probability is `7 / 27`.

2. **2022 AIME I Problem 1 (Quadratic Polynomials)** — `main.tex`, lines 81–86:
   - Quadratic polynomials $P(x)$ and $Q(x)$ with leading coefficients $2$ and $-2$ whose graphs both pass through $(16, 54)$ and $(20, 53)$ satisfy $P(x) + Q(x) = -\frac{1}{2}x + 116$ (`sum_poly_eq_linear`) and $P(0) + Q(0) = 116$ (`aime_quadratic_sum_eval_zero`).
   - Proved over any field `K` with `4 ≠ 0` and specialized to `ℝ` and `ℚ`, together with explicit real quadratic witnesses `witnessPolyP` and `witnessPolyQ` (`aime_witness_satisfies`).

3. **2021 USAMO Problem 3 (Tromino Placement and Line Clearing)** — `main.tex`, lines 87–296, Figures 2–4:
   - On an initially empty $n \times n$ board ($n \ge 2$), each move either places stones on an unoccupied L-shaped tromino $\{(i,j), (i+1,j), (i,j+1)\}$ or clears all stones from a full column or full row.
   - **Constructive sufficiency ($3 \mid n$)**: Formalizes the 6-move clearing sequence on a $3 \times 3$ board (`figure3Moves`, `figure3Moves_reachable`, `achievableEmpty_three`) and its five-phase block extension to every $(3k) \times (3k)$ board with $k \ge 1$ (`fivePhaseMoves`, `fivePhaseMoves_reachable`, `achievableEmpty_of_three_dvd`).
   - **Polynomial-method impossibility ($n = 4$ and general $3 \nmid n$)**: Assigns bivariate monomials $x^i y^j$ to board cells (`boardPoly`) and proves the exact move-count invariant (`boardPoly_reachable`, `trominoPoly_eq_clearPolys_of_empty`). Formalizes both the explicit $n = 4$ proof via $D = \{-1, \mathrm{i}, -\mathrm{i}\}$ (`not_achievableEmpty_four`) and the general $3 \nmid n$ proof via nontrivial $n$-th roots of unity (`not_achievableEmpty_of_not_three_dvd`), establishing the full characterization `usamo_tromino_achievableEmpty_iff : AchievableEmpty n ↔ 3 ∣ n`.

4. **Formalization notes Verification** — `main.tex`, lines 286–291:
   - Formalizes counterexamples (`errata_four_single_move_counterexample` and `errata_three_empty_board_counterexample`) documenting the omitted clearing multiplicities $c_i$ and $r_j$ in the displayed expressions for $C(x, y)$ and $R(x, y)$ (see `## Formalization Notes`).

## Module Map

| Module | Source correspondence | Key declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_2406_15460.lean](Papers/arxiv_2406_15460/) | Full article umbrella (`arXiv:2406.15460v1`) | Re-exports all paper modules |
| [CricketWalk.lean](Papers/arxiv_2406_15460/CricketWalk.lean) | Lines 68–80, Figure 1 (`RicardoCricket.pdf`) | `cricketStep`, `cricketWalk`, `returnProb_succ`, `returnProb_eq`, `amc8_cricket_four_hops`, `hopTrajectories_four_return_prob` |
| [QuadraticPolynomials.lean](Papers/arxiv_2406_15460/QuadraticPolynomials.lean) | Lines 81–86 (2022 AIME I Problem 1) | `sum_poly_eq_linear`, `aime_quadratic_sum_eval_zero`, `aime_quadratic_sum_eval_zero_real`, `aime_witness_satisfies` |
| [TrominoGame.lean](Papers/arxiv_2406_15460/TrominoGame.lean) | Lines 87–104, 231–295, Figures 2 & 4 | `trominoCells`, `Move`, `ReachableFrom`, `AchievableEmpty`, `boardPoly`, `boardPoly_reachable`, `trominoPoly_eq_clearPolys_of_empty` |
| [TrominoDivisibility.lean](Papers/arxiv_2406_15460/TrominoDivisibility.lean) | Lines 107–222, Figure 3 ($3 \mid n$) | `figure3Moves`, `figure3Moves_reachable`, `achievableEmpty_three`, `fivePhaseMoves`, `achievableEmpty_of_three_dvd` |
| [TrominoImpossibility.lean](Papers/arxiv_2406_15460/TrominoImpossibility.lean) | Lines 229–295, Figure 4 ($n = 4$ and $3 \nmid n$) | `rootSetFour`, `not_achievableEmpty_four`, `rootSet`, `not_achievableEmpty_of_not_three_dvd`, `usamo_tromino_achievableEmpty_iff` |
| [Errata.lean](Papers/arxiv_2406_15460/Errata.lean) | Lines 286–291 ($C(x,y)$ and $R(x,y)$ formulas) | `printedColClearPoly`, `printedRowClearPoly`, `errata_four_single_move_counterexample`, `errata_three_empty_board_counterexample` |
