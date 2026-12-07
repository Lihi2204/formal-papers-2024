# On an Erdős-Szekeres Game (`arXiv:2411.17875`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Lara Pudwell's paper *On an Erdős-Szekeres Game* (`ESgame_final.tex`),
verified unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
with zero custom axioms and zero `sorry`s.

## Formalization Notes

Formalized from Lara Pudwell, *On an Erdős-Szekeres Game*,
`ESgame_final.tex` (`arXiv:2411.17875v5`, *Discrete Mathematics &
Theoretical Computer Science*, vol. 27:1, Permutation Patterns 2024, Special issues,
published 2026-02-27, issue date 2026-03-09, `dmtcs:14855`, DOI `10.46298/dmtcs.14855`).

Six small statement-level boundary or bookkeeping discrepancies in the compiled source are documented
below together with machine-checked counterexamples and amended statements in Lean 4. All main
results of the paper hold unconditionally under the repaired invariants.

### 1. Positive Row-1 Open-Cell Requirement in States 2–4 of $\widehat{S}$ (Section 6)

- **Source location**: `ESgame_final.tex`, Section 6, lines 566, 580, and 595.
- **Note**: In the definition of the midgame family $\widehat{S}$, States 1, 5, 6, and 7
  require row 1 to have an odd or non-zero number of open cells, whereas States 2, 3, and 4 require
  row 1 to have "an even number of open cells" with `k ≥ 1`, `k ≥ 3`, and `k ≥ 2`, respectively,
  without ruling out `0` open cells (`k = a - 1`).
- **Counterexample**: In [`FiveMidgame.lean`](Papers/arxiv_2411_17875/FiveMidgame.lean), `InSHatZeroOpenAllowed` permits
  `k ≤ a - 1` in States 2–4, and `isNPosition_b5_zero_open_state2` proves that for `a = 5` the
  board `b5Board 5 4 4 4 3` (`k = 4 = a - 1` in State 2, `0` open cells in row 1) satisfies
  `InSHatZeroOpenAllowed 5` yet is an $\mathcal{N}$-position (adjacent to `fullBoard 5 5`).
- **Resolution**: `InSHat` requires `k < a - 1` (`0 < rowOpenCount a S.1 1`) in all seven families,
  under which every state in `InSHat a` (`a ≥ 5`) is proved to be a $\mathcal{P}$-position
  (`isPPosition_of_inSHat`).

### 2. Opening Lemma (Lemma 1) at `a = 5` Reaches $\widehat{E}$ Instead of $\widehat{S}$ (Section 6)

- **Source location**: `ESgame_final.tex`, Section 6, Lemma 1, lines 703–724.
- **Note**: Lemma 1 states that by the end of Player 1's fourth move in an `(a, 5)`-game for
  all `a ≥ 5`, Player 1 can leave the board in a state from $\widehat{S}$. Its proof (line 717) notes
  that for `a = 5` after Player 1's third move `(3, 3)`, the board is already in $\widehat{E}$
  (`b5Board 5 3 3 3 0 ∈ IsEHat2 5`), not in $\widehat{S}$.
- **Counterexample**: `counterexample_lemma_start_five` in [`FiveStrategy.lean`](Papers/arxiv_2411_17875/FiveStrategy.lean)
  proves that on `BoardState 5 5`, no legal Player 1 opening strategy can guarantee leaving the
  board in `InSHat 5` at the end of Player 1's first, second, third, or fourth move.
- **Resolution**: [`FiveStrategy.lean`](Papers/arxiv_2411_17875/FiveStrategy.lean) proves `lemma_start_ge_six` (for all
  `a ≥ 6`, Player 1 reaches `InSHat a` by move 3 or 4) and `lemma_start_inSHat_or_inEHat` (for all
  `a ≥ 5`, Player 1 reaches `InSHat a ∪ InEHat a` by move 3 or 4). Since every state in
  `InSHat a ∪ InEHat a` is a $\mathcal{P}$-position, Theorem 4 (`playerOneWinsMisere_five`) holds
  unconditionally for all `a ≥ 5`.

### 3. Midgame Lemma (Lemma 2) Row-1 Open-Cell Guards (Section 6)

- **Source location**: `ESgame_final.tex`, Section 6, Lemma 2, lines 729–731.
- **Note**: Lemma 2 is stated for every state in $\widehat{S}$ without a lower bound on the
  number of open cells in row 1, even though the proof switches to endgame Lemma 3
  once row 1 has `1` open cell (for States 1, 5, 6, 7) or `2` open cells (for States 2, 3, 4; line
  1445). Moreover, in State 2 with `2` open cells in row 1, Player 2 can eliminate two columns in
  row 2 at once.
- **Counterexample**: `counterexample_lemma_midgame` in [`FiveMidgame.lean`](Papers/arxiv_2411_17875/FiveMidgame.lean)
  gives two verified boundary witnesses on `BoardState 5 5`:
  - From State 6 with `1` open cell in row 1 (`b5Board 5 3 2 1 0`), Player 2's move `(4, 1)` leaves
    `0` open cells in row 1, after which no legal reply lies in `InSHat 5`.
  - From State 2 with `2` open cells in row 1 (`b5Board 5 2 2 2 1`), Player 2's move `(3, 2)` moves
    to `b5Board 5 3 3 2 1`, after which no legal reply lies in `InSHat 5` (Player 1 enters `InEHat 5`
    via `(4, 2)`, reaching `b5Board 5 4 4 2 1 ∈ IsEHat3 5`).
- **Resolution**: `lemma_midgame` in [`FiveMidgame.lean`](Papers/arxiv_2411_17875/FiveMidgame.lean) adds the sharp guards
  `2 ≤ rowOpenCount a S.1 1` and `IsSHat2 a S → 3 ≤ rowOpenCount a S.1 1`.

### 4. Endgame Lemma (Lemma 3) Boundary Transitions (Section 6)

- **Source location**: `ESgame_final.tex`, Section 6, Lemma 3, lines 1440–1442
  and 1445–1460 (and line 1467 in the proof of Theorem 4).
- **Note**: Lemma 3 states that from any state in $\widehat{S}$ with non-zero open cells in
  row 1, Player 1 always has a response turning the board into a state in $\widehat{E}$ (while line
  1467 restricts to at most `2` open cells in row 1). Even under the exact endgame boundary
  trigger (`rowOpenCount a S.1 1 = 1` or State 2 with `rowOpenCount a S.1 1 = 2`), a reply may
  instead win directly at `fullBoard a 5` or remain in $\widehat{S}$ (`rowOpenCount = 1`).
- **Counterexample**: `counterexample_lemma_end` in [`FiveMidgame.lean`](Papers/arxiv_2411_17875/FiveMidgame.lean) verifies
  two witnesses on `BoardState 5 5`:
  - From State 1 with `1` open cell in row 1 (`b5Board 5 3 2 2 2`), Player 2 playing `(3, 4)` reaches
    `b5Board 5 3 3 3 3`, whose winning reply `(4, 4)` reaches `fullBoard 5 5` rather than `InEHat 5`.
  - From State 4 with `2` open cells in row 1 (`b5Board 5 2 1 1 0`), Player 2 playing `(3, 1)` reaches
    `b5Board 5 3 1 1 0`, from which no legal reply lies in `InEHat 5` (Player 1 stays in `InSHat 5`).
  In addition, from State 7 with `1` open cell in row 1 when Player 2 plays `(c, 3)` (`c < a - 3`)
  or in row 4 (proof line 1459), Player 1 stays in $\widehat{S}$ (State 6 or State 7, with
  `rowOpenCount = 1`).
- **Resolution**: `lemma_end_boundary_step` in [`FiveMidgame.lean`](Papers/arxiv_2411_17875/FiveMidgame.lean) proves that at
  the exact boundary (`rowOpenCount a S.1 1 = 1 ∨ (IsSHat2 a S ∧ rowOpenCount a S.1 1 = 2)`),
  Player 1 always reaches `InEHat a ∪ {fullBoard a 5} ∪ {U ∈ InSHat a | rowOpenCount a U.1 1 = 1}`,
  and `isPPosition_of_inSHat` proves by well-founded induction on `boardDigraph a 5` that every
  state in `InSHat a ∪ InEHat a` is a $\mathcal{P}$-position.

### 5. Non-Uniqueness of Permutations Producing a `b = 3` Board (Section 7.2)

- **Source location**: `ESgame_final.tex`, Section 7.2, line 1494 (cf. Section 2, line 234).
- **Note**: Section 7.2 remarks that "when $b = 2$ and $b = 3$, the permutations are unique,"
  whereas Section 2 (line 234) notes that both $\pi = 132$ and $\pi = 312$ eliminate the $2 \times 2$
  region `[1, 2] × [1, 2]`, which is valid in every `(a, 3)`-game for `a ≥ 3`.
- **Counterexample**: In [`OtherDirections.lean`](Papers/arxiv_2411_17875/OtherDirections.lean),
  `small_perm_board_nonuniqueness`, `exists_playTrace_perm213_and_perm231`, and
  `not_injective_avoidsPermToBoard` prove that `avoidsPermToBoard` is injective when `b = 2`
  (`avoidsPermToBoard_injective_two`), yet fails to be injective for every `a ≥ 3` and `b ≥ 3`
  (both `132` / `312` and `213` / `231` avoid `(3, 3)` and have identical eliminated cell sets).

### 6. Board-Shading vs. Permutation-Game Move Counts for `b = 4` (Section 7.3, Table 1)

- **Source location**: `ESgame_final.tex`, Section 7.3, Table 1, lines 1498 and 1511.
- **Note**: Table 1 lists `"2a - 3 or 2a - 1"` moves under Player 1's `b = 4` strategy, while
  every other entry (`a`, `2a - 2`, `2a - C .. 4a - 6`) counts moves in the permutation game
  (ending on Player 2's final losing permutation move, which is always even when Player 1 wins).
  Since the board game ends once Player 1 eliminates `(a - 1, 3)` (`fullBoard a 4`), `2a - 3` and
  `2a - 1` count board-shading moves, one fewer than the corresponding permutation-game move counts.
- **Resolution**: [`FourStrategy.lean`](Papers/arxiv_2411_17875/FourStrategy.lean) formalizes both counts explicitly:
  `b4StrategyBoardTrace_moves_eq`, `exists_b4StrategyBoardTrace_short`, and
  `exists_b4StrategyBoardTrace_long` prove that every complete board trace under Player 1's `b = 4`
  strategy has `2a - 3` or `2a - 1` board moves, while `gameEndTurn_permStrategyB4_even_and_ne_odd`,
  `gameEndTurn_permStrategyB4_eq_of_avoids`, `exists_permStrategy_gameEndTurn_b4_short`, and
  `exists_permStrategy_gameEndTurn_b4_long` prove that `gameEndTurn` in the permutation game is
  always even (never `2a - 3` or `2a - 1`) and equals `2a - 2` or `2a` against non-suicidal Player 2
  play. Analogously, for `b = 5`, [`FiveStrategy.lean`](Papers/arxiv_2411_17875/FiveStrategy.lean) proves `2a - 3` to
  `4a - 7` board moves (`b5NextBoard_run_bounds`) and `2a - 2` to `4a - 6` permutation moves
  (`permStrategyB5_gameEndTurn_bounds`).

## Source & Attribution

- **Title**: *On an Erdős-Szekeres Game*
- **Author(s)**: Lara Pudwell
- **Copyright**: Copyright © 2026 Lara Pudwell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.17875 (`arXiv:2411.17875v5`, submitted 2024-11-28; DOI:
  https://doi.org/10.46298/dmtcs.14855; *Discrete Mathematics & Theoretical Computer Science*, vol.
  27:1, Permutation Patterns 2024, Special issues, published 2026-02-27, issue date 2026-03-09,
  `dmtcs:14855`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source paper. No endorsement
  by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: Every declaration in the paper directory resides strictly inside
  `Papers.arxiv_2411_17875`.
- **Discrepancies**: Six statement-level discrepancies identified in the compiled LaTeX source are
  documented with machine-checked counterexamples and amended statements in
  `## Formalization Notes`.

## Module Overview

1. [`PermutationGame.lean`](Papers/arxiv_2411_17875/PermutationGame.lean) — Sections 1–2:
   - Seidenberg pairs `seidenbergPair`, longest ending monotone subsequence lengths `incEndLen` and
     `decEndLen`, `seidenbergPair_injective`, the Erdős–Szekeres theorem (`erdos_szekeres`,
     `erdos_szekeres_patternPerm`), and sharpness (`exists_perm_avoids_monotone`).
   - One-entry extension `extendPerm`, shaded and eliminated board sets `seidenbergShadedSet` /
     `seidenbergElimSet`, Proposition 1 (`prop_legal_moves_quadrant`), and the worked example
     $\pi = 163425$ (`examplePerm163425_board_and_moves`).
   - Competitive misère and normal permutation games (`PermStrategy`, `playTrace`, `gameEndTurn`,
     `PlayerOneWinsMisere`, `PlayerTwoWinsMisere`, `PlayerOneWinsNormal`, `PlayerTwoWinsNormal`),
     the avoidance digraph `miserePermDigraph`, and P/N determinacy (`playerOneWinsMisere_iff_perm_isNPosition`,
     `playerOneWinsMisere_iff_not_playerTwoWinsMisere`).
2. [`SmallBoardStrategies.lean`](Papers/arxiv_2411_17875/SmallBoardStrategies.lean) — Sections 2–4:
   - Finite $(b - 1) \times (a - 1)$ board-shading game (`BoardState`, `IsBoardLegalMove`,
     `elimCell`, `boardDigraph`), exact bisimulation with the permutation game
     (`perm_board_bisimulation`, `perm_grundy_eq_board_grundy`,
     `playerOneWinsMisere_iff_board_isNPosition`, `playerTwoWinsMisere_iff_board_isPPosition`),
     row-profile coordinates `ofRowLengths`, and transpose symmetry (`playerOneWinsMisere_comm`,
     `playerTwoWinsMisere_comm`).
   - Section 3 (`b = 2`): exact parity characterization (`playerOneWinsMisere_two_iff`,
     `playerTwoWinsMisere_two_iff`).
   - Section 4 (`b = 3`): class-$\mathcal{P}$ invariant `isPPosition_b3_diag`, unconditional Player 1
     win (`playerOneWinsMisere_three`, `playerOneWinsMisere_three_left`), and the explicit
     left-to-right maxima strategy `permStrategyB3` (`isWinningMisereStrategyP1_permStrategyB3`).
3. [`FourStrategy.lean`](Papers/arxiv_2411_17875/FourStrategy.lean) — Section 5 & Table 1 (`b = 4`):
   - `b4Board`, invariant `InB4Invariant`, `b4Response`, `b4_opening_step`, `inB4Invariant_step`,
     `isPPosition_of_inB4Invariant`, `playerOneWinsMisere_four`, `playerOneWinsMisere_four_left`,
     and explicit `permStrategyB4` (`isWinningMisereStrategyP1_permStrategyB4`).
   - Board trace counts (`b4StrategyBoardTrace_moves_eq`: `2a - 3` or `2a - 1` board moves) vs.
     permutation move counts (`gameEndTurn_permStrategyB4_even_and_ne_odd`,
     `gameEndTurn_permStrategyB4_eq_of_avoids`: `2a - 2` or `2a` moves).
4. [`FiveMidgame.lean`](Papers/arxiv_2411_17875/FiveMidgame.lean) — Section 6 (Lemmas 2–3):
   - `b5Board`, open-cell counters `rowOpenCount` / `colOpenCount`, seven-family midgame invariant
     `InSHat`, three-family endgame invariant `InEHat`, tit-for-tat closure `inEHat_step` /
     `isPPosition_of_inEHat`, repaired midgame lemma `lemma_midgame`, repaired boundary endgame lemma
     `lemma_end_boundary_step`, unified closure `isPPosition_of_inSHat`, and boundary
     counterexamples (`isNPosition_b5_zero_open_state2`, `counterexample_lemma_midgame`,
     `counterexample_lemma_end`).
5. [`FiveStrategy.lean`](Papers/arxiv_2411_17875/FiveStrategy.lean) — Section 6 (Lemma 1, Theorem 4) & Table 1 (`b = 5`):
   - Opening analysis (`lemma_start_ge_six`, `lemma_start_inSHat_or_inEHat`,
     `counterexample_lemma_start_five`), Theorem 4 (`playerOneWinsMisere_five`,
     `playerOneWinsMisere_five_left`), explicit board strategy `b5NextBoard`
     (`b5NextBoard_run_bounds`: `2a - 3` to `4a - 7` board moves), and explicit permutation strategy
     `permStrategyB5` (`isWinningMisereStrategyP1_permStrategyB5`, `permStrategyB5_gameEndTurn_le`,
     `permStrategyB5_gameEndTurn_bounds`: even `N` in `[2a - 2, 4a - 6]`).
6. [`OtherDirections.lean`](Papers/arxiv_2411_17875/OtherDirections.lean) — Sections 2 & 7.1–7.2:
   - Normal-play reduction `normalFromMisereStrategy` (`playerOneWinsNormal_iff_playerOneWinsMisere_pred`,
     `playerTwoWinsNormal_iff_playerTwoWinsMisere_pred`), explicit `b = 2` strategy
     `normalStrategyB2P2`, and normal-play winners for `2 ≤ b ≤ 6` (`playerTwoWinsNormal_two`,
     `playerOneWinsNormal_three_iff`, `playerOneWinsNormal_four`, `playerOneWinsNormal_five`,
     `playerOneWinsNormal_six`).
   - Board injectivity for `b = 2` (`avoidsPermToBoard_injective_two`), non-uniqueness for all
     `3 ≤ a, 3 ≤ b` (`small_perm_board_nonuniqueness`, `not_injective_avoidsPermToBoard`), and the
     `{R, B, P}` boundary-word map `boardBoundaryWord` (`boardBoundaryWord_examplePerm163425`,
     `mem_P_boardBoundaryWord`, `head?_boardBoundaryWord_ne_B`, `getLast?_boardBoundaryWord_ne_R`,
     `not_infix_RB_boardBoundaryWord`).
7. [`MoveCountRange.lean`](Papers/arxiv_2411_17875/MoveCountRange.lean) — Section 3 & Section 7.3 (Table 1):
   - General lower and upper move bounds (`min_ab_le_gameEndTurn`, `b_le_gameEndTurn`,
     `exists_strategies_gameEndTurn_eq_b`, `exists_strategies_gameEndTurn_eq_max`).
   - Explicit `b = 2` strategy `permStrategyB2` (`permStrategyB2_moves_and_win`,
     `permStrategyB2_p2_moves_and_win`, `gameEndTurn_permStrategyB2_eq_a_of_avoids`) and `b = 3`
     strategy length theorem (`gameEndTurn_permStrategyB3_eq_of_open_avoiding`,
     `gameEndTurn_permStrategyB3_le_and_attained`).
8. [`BoardEnumeration.lean`](Papers/arxiv_2411_17875/BoardEnumeration.lean) — Section 7.4 (Table 2):
   - Order isomorphism with bounded `YoungDiagram`s (`boardStateOrderIsoYoungDiagram`,
     `boardStateOrderIsoYoungDiagram_transpose`), binomial enumeration (`card_allBoardStates`,
     `natCard_boardState`), decidable `BoolTrie` dynamic programming (`isBoardPPosBool_eq_true_iff`,
     `pPositionBoardCount_eq_card_filter`), closed forms (`pPositionBoardCount_two`,
     `pPositionBoardCount_three`), and verified evaluation of all 30 Table 2 entries for
     `2 ≤ b ≤ 6`, `b ≤ a ≤ 9` (`table2_pPositionBoardCounts`).
