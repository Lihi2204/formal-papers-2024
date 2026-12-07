# Variance Reduction in Texas Hold'em and in Video Poker (`arXiv:2409.03607v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stewart N. Ethier, *"Variance reduction in Texas hold'em and in video poker"* ([`arXiv:2409.03607v2`](https://arxiv.org/abs/2409.03607v2), 2024-09-05; `main.tex`).

## Source & Attribution

- **Title**: *Variance reduction in Texas hold'em and in video poker*
- **Author(s)**: Stewart N. Ethier
- **Copyright**: Copyright © 2024 Stewart N. Ethier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.03607v2 (`arXiv:2409.03607v2`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion Formalization Notes below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2409_03607.lean` and `Papers/arxiv_2409_03607/*.lean` compile cleanly with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms and zero `native_decide`. All declarations live in `namespace Papers.arxiv_2409_03607`.

The formalization covers the mathematical development of `arXiv:2409.03607v2` (with Section 3.1/3.2 exact rational single-play moments from Ethier 2010 and Ethier–Kim–Lee 2019 C++/Mathematica computations passed as explicit parameters as detailed below):

1. **General Exchangeability & Conditional Variance Framework** (`ExchangeabilityVariance.lean`):
   - `sampleMean` (Eqs. (1) and (17)), `IsExchangeable` bridged to `TauCeti.Probability.ExchangeableAt` (`isExchangeable_iff_exchangeableAt`), mean preservation (Eq. (2), `exchangeable_integral_sampleMean`), variance formula (Eq. (3), `exchangeable_variance_sampleMean`), and upper bounds (Section 4 Conclusions, `exchangeable_variance_sampleMean_le`, `exchangeable_variance_sampleMean_lt`).
   - Law of total variance $\mathrm{Var}(X) = V_{\text{deal}} + V_{\text{draw}}$ (Eq. (16), `variance_eq_vDeal_add_vDraw`) and conditionally i.i.d. return formulas (`IsCondIID`, Eqs. (18)–(24)).
2. **Texas Hold'em, Run $n$ Times** (Section 2, `HoldemRiver*`, `HoldemTurn*`, `HoldemPreflop*`):
   - **Section 2.1 (One card to come)**: exact without-replacement river space (`RiverSample`, `riverMeasure`) bridged to `TauCeti.Probability.sampleWithoutReplacement` and `TauCeti.Probability.hypergeometricPMF`; general formulas Eqs. (4)–(5) and Eqs. (6)–(7), muck/burn limit `1 ≤ n ≤ 44 - (2m + 3)`, `n = 44` zero-variance boundary, negative covariance (`river_covariance_eq_neg_var_div`), Example 1 + Table 1, and Example 2 + Eqs. (8)–(9) + Table 2.
   - **Section 2.2 (Two cards to come)**: `893970` two-run count (`turnRunItTwiceCount_eq`), `1 ≤ n ≤ 21 - m` (`turn_max_runs_bound`), full `bestHand7` verification of all `990` turn-river pairs in Example 3, 11-subset partition (Table 3), Footnote 2 (`97/666`), exact `n`-run space (`turnRunsMeasure`), two-run joint win probability (`38/2365`), negative covariance (`-153643/42144300`), Eqs. (10)–(11), Table 4, and `3.68` standard-deviation z-score (`ex2_fourRuns_sd_zscore`).
   - **Section 2.3 (Five cards to come)**: `1648260405792` two-run count (`preflopRunItTwiceCount_eq`), `1 ≤ n ≤ ⌊(48 - (2m + 3))/5⌋` (`preflop_max_runs_bound`), 56-tuple suit simplex (`suitSimplex`), multivariate hypergeometric weight/measure (`TauCeti.Probability.multivariateHypergeometricMeasure`), concrete `n`-run measure (`runsMeasure`), Eqs. (12)–(15), Table 5, and the exact `bestHand7` classification (`HoldemPreflopClass.lean`, `HoldemPreflop.lean`) accounting for the 14 non-King board straight-flush ties per player.
3. **$n$-Play Video Poker** (Section 3, `VideoPokerModel.lean`, `VideoPokerOrbits.lean`, `VideoPokerGames.lean`, `VideoPokerTables.lean`):
   - Two-stage deal-then-draw probability space (`videoPokerMeasure`), `IsExchangeable`, `IsCondIID` given both the dealt hand (`dealSigma`) and its suit-equivalence class (`classSigma`), invariance of `V_deal` and `V_draw` between raw hand and equivalence class, and specializations of Eq. (16) and Eqs. (18)–(24).
   - Full-pay 9/6 Jacks or Better pay table `(800, 50, 25, 9, 6, 4, 3, 2, 1, 0)`, Burnside-lemma proof of `134,459` equivalence classes (`card_handEquiv_quotient`), dealt royal flush probability `4 / 2598960 = 1 / 649740` (`dealt_royalFlush_prob`), existence of an optimal hold strategy (`exists_optimal_strategy`), equivalence-class invariance of optimal expected return (`optimal_singlePlayCondMean_invariant`), conditional hold-level suit-equivariance when optimal holds are strictly unique (`suitEquivariant_of_unique_optimal_hold`), and the explicit tied-hold witness `10♠-10♥-J♣-Q♦-K♣` (`job_tied_optimal_holds_example`, `41 / 47`) illustrating Section 3.1's *essential uniqueness* (identical conditional return distribution and moments across equivalence classes rather than strict hold uniqueness on every hand).
   - Full-pay Deuces Wild pay table `(800, 200, 25, 15, 9, 5, 3, 2, 2, 1, 0)` and Burnside-lemma proof of `102,359` equivalence classes (`card_deucesWildHandEquiv_quotient`).
   - **Note on Section 3.1 & 3.2 Single-Play Exact Moments**: Following Sections 3.1–3.2 of `arXiv:2409.03607v2`, which take the exact single-play rational moments `E[R_1]`, `Var(R_1)`, and `V_deal` for optimal Jacks or Better and minimum-variance optimal Deuces Wild from Ethier (2010) and Ethier–Kim–Lee (2019) C++/Excel/Mathematica enumerations rather than deriving them inside the paper, `job_vDraw_and_nPlay_formulas` and `dw_vDraw_and_nPlay_formulas` take those single-play moments as explicit hypotheses `(hMean1, hVar1, hVDeal1)` together with equivalence-class invariance of single-play conditional first and second moments (`singlePlayCondMean`, `singlePlayCondSecondMoment`, without requiring hold-level suit-equivariance; jointly exhibited in `videoPokerTables_nonvacuity`), and deduce `V_draw` (`jobVDraw`, `dwVDraw`), Eq. (18) and Eqs. (19)–(21) for all `n ≥ 1`, exact and 6-decimal entries of Tables 6 and 7 (`job_table5_exact`, `job_table5_decimals`, `dw_table6_exact`, `dw_table6_decimals`), and the 100-play standard-deviation reduction factors `3.02` and `2.77` (`job_sd_reduction_100`, `dw_sd_reduction_100`).

## Formalization Notes

During the formalization of Stewart N. Ethier, *"Variance reduction in Texas hold'em and in video poker"* (`arXiv:2409.03607v2`, compiled from `main.tex`), five discrepancies were identified—three mathematical oversights in Examples 1, 2, and 4 and two typographical slips in displayed formulas in Example 3. All five are verified by explicit counterexamples and paired with exact repaired formulas and values under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Example 1 (`main.tex:109`, Table 1): `14` True Outs vs `15` Claimed

- **Source location**: Section 2.1, Example 1 (`main.tex:109`) and Table 1 (`main.tex:112–127`), `arXiv:2409.03607v2`.
- **Discrepancy**: With Player 1 holding `10♠-10♣`, Player 2 holding `K♥-K♦`, and board `K♠-Q♠-J♠-7♦`, the text states that *"Player 1 has 15 outs, and there is no possibility of a tie"*, counting all nine unseen spades (`2♠–9♠`, `A♠`), the three non-spade aces (`A♣, A♦, A♥`), and the three remaining nines (`9♣, 9♦, 9♥`), and uses `o = 15` in Table 1. However, `7♠` pairs the `7♦` on the turn and gives Player 2 a kings-full-of-sevens full house (`K-K-K-7-7`), which beats Player 1's king-high spade flush (`K-Q-J-10-7`). Thus Player 1 actually has `o = 14` outs (`t = 0` ties, `30` losses).
- **Formal verification & repair** (`Papers/arxiv_2409_03607/HoldemRiverExamples.lean`):
  - Counterexample: `Papers.arxiv_2409_03607.ex1a_sevenSpades_counterexample` verifies that `7♠ ∈ ex1aUnseen ∩ ex1aClaimedWinCards`, evaluates Player 1's hand to `⟨.flush, [11, 10, 9, 8, 5]⟩` and Player 2's hand to `⟨.fullHouse, [11, 5]⟩`, and proves Player 1 loses.
  - True counts & repaired moments: `Papers.arxiv_2409_03607.ex1a_true_counts` proves `14` wins, `0` ties, `30` losses over all `44` unseen cards; `Papers.arxiv_2409_03607.ex1a_repaired_mean_variance` and `Papers.arxiv_2409_03607.ex1a_repaired_table_values` give the repaired mean `7/22` (`≈ 0.318182`) and variances `105/484`, `2205/20812`, `1435/20812`, `525/10406` for `n = 1, 2, 3, 4` directly on `ex1aReturn` (`bestHand7`), alongside `ex1a_table1_values` and `ex1a_table1_decimals` verifying the Table 1 numbers under `o = 15`.

### 2. Example 2 (`main.tex:144`, Eqs. (8)–(9), Table 2): `10` True Ties vs `9` Claimed

- **Source location**: Section 2.1, Example 2 (`main.tex:144`), Equations (8) (`main.tex:145–147`) and (9) (`main.tex:149–151`), and Table 2 (`main.tex:154–169`), `arXiv:2409.03607v2`.
- **Discrepancy**: With Player 1 holding `10♦-10♣`, Player 2 holding `K♥-K♦`, and board `K♠-Q♠-J♠-A♠`, the text states that *"Player 2 can win with a jack, queen, king, or ace, and can tie with a spade. Thus, o = 10 and t = 9"*. Because there are only `9` unseen spades (all giving a royal or spade flush on the board), the text overlooks `10♥` (the fourth ten, since `10♠` is already among the `9` spades), which puts an ace-high broadway straight `A-K-Q-J-10` on the board so both players tie. Hence `(o, t) = (10, 10)` rather than `(10, 9)`.
- **Formal verification & repair** (`Papers/arxiv_2409_03607/HoldemRiverExamples.lean`):
  - Counterexample: `Papers.arxiv_2409_03607.ex1b_tenHearts_counterexample` verifies that `10♥ ∈ ex1bUnseen \ ex1bClaimedTieCards` gives both players `⟨.straight, [12]⟩` under `bestHand7`.
  - True counts & repaired moments: `Papers.arxiv_2409_03607.ex1b_true_counts` proves `10` wins, `10` ties, `24` losses; `Papers.arxiv_2409_03607.ex1b_repaired_mean_variance` and `Papers.arxiv_2409_03607.ex1b_repaired_table_values` prove the repaired mean `15/44` (`≈ 0.340909`) and variances `325/1936`, `6825/83248`, `13325/249744`, `1625/41624` for `n = 1, 2, 3, 4` directly on `ex1bReturn` (`bestHand7`), alongside `ex1b_claimed_mean`, `ex1b_claimed_variance`, `ex1b_table2_values`, and `ex1b_table2_decimals` for `(o, t) = (10, 9)`.

### 3. Example 3 (`main.tex:215`): Typographical Slip `m₁` for `m₃` in `p(m)`

- **Source location**: Section 2.2, Example 3, displayed equation for `p(m)` (`main.tex:212–217`), `arXiv:2409.03607v2`.
- **Discrepancy**: In the numerator of `p(m)`, case (c) (kings full of nines by drawing a red king from subset 3 and any card other than a red king or `9♣`) is printed as `m₁(m - m₃ - m₉)` instead of `m₃(m - m₃ - m₉)`. At the initial counts `m = (1, 2, 2, 1, 3, 1, 3, 3, 1, 7, 21)`, `m₁ = 1` whereas `m₃ = 2`, so evaluating the printed formula literally yields `97/990` rather than the stated `139/990` (note that `m₁(m - m₃ - m₉)` also double-counts `m₁` with `m₃` omitted and fails when `m₃ = 0`).
- **Formal verification & repair** (`Papers/arxiv_2409_03607/HoldemTurnCounts.lean`, `HoldemTurnHandClass.lean`):
  - Counterexample: `Papers.arxiv_2409_03607.ex2_printedP_counterexample` proves `ex2PrintedP ex2InitCounts = 97 / 990 ≠ 139 / 990`.
  - Repaired formula: `Papers.arxiv_2409_03607.ex2TrueP` replaces `m₁` with `m₃`, matches `bestHand7` win counts over arbitrary subsets `S ⊆ ex2Rem45` (`ex2_subset_winPairs_card`), and gives `139/990` initially (`ex2_init_counts_and_winPairs`) and `97/666` in Footnote 2 (`main.tex:219`; formalized as `ex2_footnote1_tv_prob`).

### 4. Example 3 (`main.tex:229`): Repeated $\binom{m_{10}}{2} p(\mathbf{m} - 2\mathbf{e}_{10})$ Term in $\mathrm{P}(R_1 = 1, R_2 = 1)$

- **Source location**: Section 2.2, Example 3, displayed equation for $\mathrm{P}(R_1 = 1, R_2 = 1)$ (`main.tex:224–234`), `arXiv:2409.03607v2`.
- **Discrepancy**: On `main.tex:229`, the fourth term from event (d) (drawing two tens from subset 8 for tens full of kings) is printed as $\binom{m_{10}}{2} p(\mathbf{m} - 2\mathbf{e}_{10})$, duplicating the flush term on `main.tex:231` and omitting $\binom{m_8}{2} p(\mathbf{m} - 2\mathbf{e}_8)$. With `m₈ = 3` and `m₁₀ = 7`, evaluating the printed display (even using the repaired `p`) gives `916/49665` instead of `38/2365`.
- **Formal verification & repair** (`Papers/arxiv_2409_03607/HoldemTurnCounts.lean`, `HoldemTurn.lean`):
  - Counterexample: `Papers.arxiv_2409_03607.ex2_printedJointProb_counterexample` proves `ex2PrintedJointProb ex2InitCounts = 916 / 49665 ≠ 38 / 2365`.
  - Repaired formula & proof: `Papers.arxiv_2409_03607.ex2TrueJointProb` restores $\binom{m_8}{2} p(\mathbf{m} - 2\mathbf{e}_8)$, giving `38/2365` (`ex2_trueJointProb_eq`), which is independently proved directly on `turnRunsMeasure` and `bestHand7` in `Papers.arxiv_2409_03607.ex2Return_jointWin` (yielding $\mathrm{Cov}(R_1, R_2) = -153643/42144300$, Eqs. (10)–(11), and Table 4).

### 5. Example 4 (`main.tex:278`, Eq. (12)): Board Straight Flushes in `A♦-A♣` vs `A♠-A♥`

- **Source location**: Section 2.3, Example 4 (`main.tex:278`) and Equation (12) (`main.tex:285–289`), `arXiv:2409.03607v2`.
- **Discrepancy**: The text states: *"The only way to have a different result is if the board shows four or more cards of the same suit, which gives the player with the ace of that suit a flush (or straight flush) and the win."* This overlooks the `7` non-King-high straight flushes in each suit (`6-2` through `Q-8`) appearing on the 5-card board (`7 × 4 = 28` boards total; `14` in clubs/diamonds and `14` in hearts/spades). On any of those `28` boards, the board straight flush beats a player's ace-high flush (or shares the Ace-high straight flush when `K-Q-J-10-9` is excluded), so neither player improves the board and the pot is split. Only the King-high board straight flush `K-Q-J-10-9` allows the matching ace to make a royal flush (`A-K-Q-J-10`). Consequently, on actual `bestHand7` evaluation:
  - Player 1 wins on `37,224 - 14 = 37,210` boards (`37210/1712304` instead of `37224/1712304 = 1/46`);
  - Player 2 wins on `37,210` boards (`37210/1712304` instead of `1/46`);
  - The players tie on `1,637,856 + 28 = 1,637,884` boards (`1637884/1712304` instead of `44/46`);
  - The single-run mean remains `1/2`, while the true single-run variance is `18605/1712304 ≈ 0.010865` rather than `1/92 ≈ 0.010870`.
- **Formal verification & repair** (`Papers/arxiv_2409_03607/HoldemPreflopData.lean`, `HoldemPreflopClass.lean`, `HoldemPreflop.lean`):
  - Counterexample: `Papers.arxiv_2409_03607.ex5BoardSF6_counterexample` shows that on `{6♣, 5♣, 4♣, 3♣, 2♣}` (`max(i, j) = 5 ≥ 4`), both players achieve identical `bestHand7` rank and tie; `Papers.arxiv_2409_03607.bestHand7_all_nonKing_clubSF_tie` extends this to all 7 non-King club straight-flush boards while showing `K♣-Q♣-J♣-10♣-9♣` wins for Player 1.
  - Exact classification & repaired moments: `Papers.arxiv_2409_03607.ex5_actual_outcome_iff` characterizes exact `bestHand7` wins/losses over all `1,712,304` 5-card boards; `Papers.arxiv_2409_03607.actualRunReturn_dist`, `Papers.arxiv_2409_03607.actualRunReturn_mean`, and `Papers.arxiv_2409_03607.variance_actualRunReturn` prove the repaired single-run distribution, mean `1/2`, and variance `18605/1712304 ≠ 1/92`, alongside the paper's Eqs. (12)–(15) and Table 5 on `paperRunReturn`.

## Module Map

| Module | Paper Coverage & Key Declarations |
| :--- | :--- |
| `Papers/arxiv_2409_03607.lean` | Umbrella re-exporting all 17 leaf modules |
| `Papers/arxiv_2409_03607/PokerHands.lean` | 52-card deck, `evalHand5`, `bestHand7`, `HandEquiv`, `evalDeucesWild5`, `DeucesWildHandEquiv` |
| `Papers/arxiv_2409_03607/ExchangeabilityVariance.lean` | `sampleMean`, `IsExchangeable`, `vDeal`, `vDraw`, `IsCondIID`, Eqs. (1)–(3), (16), (18)–(24) |
| `Papers/arxiv_2409_03607/HoldemRiver.lean` | Sec 2.1, `riverMeasure`, `TauCeti` hypergeometric bridge, Eqs. (4)–(7) |
| `Papers/arxiv_2409_03607/HoldemRiverExamples.lean` | Examples 1–2, Tables 1–2, Eqs. (8)–(9), repaired `o = 14` and `(o, t) = (10, 10)` |
| `Papers/arxiv_2409_03607/HoldemTurnData.lean` | Sec 2.2 `893970`, `21 - m`, Example 3 setup, Table 3, events `(a)–(f)` |
| `Papers/arxiv_2409_03607/HoldemTurnHandClass.lean` | Exhaustive `bestHand7` proof over all `990` turn-river pairs (`ex2_no_ties`, `ex2_p1_win_iff`, 4 live runs) |
| `Papers/arxiv_2409_03607/HoldemTurnCounts.lean` | `ex2TrueP`, Footnote 2 (`97/666`), printed-formula counterexamples, `38/2365`, Table 4 bounds |
| `Papers/arxiv_2409_03607/HoldemTurnSpace.lean` | `turnRunsMeasure`, `ex2Return`, `IsExchangeable`, marginals & single-run variance |
| `Papers/arxiv_2409_03607/HoldemTurn.lean` | `ex2Return_jointWin`, `covariance_ex2Return`, Eqs. (10)–(11), Table 4 (`table3_Hellmuth`), `3.68` z-score |
| `Papers/arxiv_2409_03607/HoldemPreflopData.lean` | Example 4 setup, 56-tuple `suitSimplex`, board straight flushes, Table 5 bounds |
| `Papers/arxiv_2409_03607/HoldemPreflopClass.lean` | Exact `bestHand7` classification of all `1,712,304` 5-card preflop boards (`ex5_actual_outcome_iff`) |
| `Papers/arxiv_2409_03607/HoldemPreflopSpace.lean` | `1648260405792`, max-run bound, `TauCeti` multivariate hypergeometric bridge, `runsMeasure` |
| `Papers/arxiv_2409_03607/HoldemPreflop.lean` | Sec 2.3 Eqs. (12)–(15), Table 5 (`table4_AAvAA`), `ex5BoardSF6_counterexample`, repaired `bestHand7` moments |
| `Papers/arxiv_2409_03607/VideoPokerModel.lean` | Sec 3 `videoPokerMeasure`, `dealSigma`/`classSigma`, `IsCondIID`, specializations of Eqs. (16), (18)–(24) |
| `Papers/arxiv_2409_03607/VideoPokerOrbits.lean` | `S₄` tuple-orbit stabilizer counting for Burnside's lemma on 5-card hands (`134459` & `102359`) |
| `Papers/arxiv_2409_03607/VideoPokerGames.lean` | Sec 3.1–3.2 pay tables, Burnside class counts, `dealt_royalFlush_prob`, `exists_optimal_strategy` |
| `Papers/arxiv_2409_03607/VideoPokerTables.lean` | Sec 3.1–3.2 `V_draw` deductions, `job_table5_*`, `dw_table6_*` (Tables 6–7), `3.02` & `2.77` SD ratios |
