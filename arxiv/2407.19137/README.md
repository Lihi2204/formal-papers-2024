# Completely Greedy Coin Sets (`arXiv:2407.19137v1`)

Lean 4 formalization of **Andrew J. Young**, *"Completely greedy coin sets"* (`arXiv:2407.19137v1`, submitted 2024-07-26).

## Formalization Notes

1. **Section 3, Eq. (1) (`\label{eq_greedy_coin_purse}`, `main.tex:188-198`)**:
   In `arXiv:2407.19137v1`, Section 3 states that for any finite coin set $\mathcal{C} = \{c_1, \ldots, c_n\}$ and any integer $N \ge c_n$, the optimal coin purse size $f_N(\mathcal{C})$ satisfies
   $$f_N(\mathcal{C}) \ge \left\lfloor \frac{N}{c_n} \right\rfloor + \sum_{k=1}^{n-1} \left\lfloor \frac{c_{k+1} - 1}{c_k} \right\rfloor,$$
   and remarks that equality holds when $\mathcal{C}$ is greedy.

   This inequality does not hold in general for the optimal coin purse size $f_N(\mathcal{C})$, even when $\mathcal{C}$ is finite, completely greedy, and completely unique, because an optimal coin purse may use non-greedy subset sums:
   - For $\mathcal{C} = \{1, 2, 3\}$ and $N = 3$ (a finite completely greedy coin set with $c_1 = 1, c_2 = 2, c_3 = 3$), the right-hand side evaluates to $\lfloor 3/3 \rfloor + \lfloor 1/1 \rfloor + \lfloor 2/2 \rfloor = 3$, whereas the two-coin list $[1, 2]$ already represents $\{1, 2, 3\}$ via $1, 2, 1+2$, so $f_3(\mathcal{C}) \le 2 < 3$.
   - For $\mathcal{C} = \{1, 2, 5\}$ and $N = 5$ (which is both completely greedy and completely unique, with $c_1 = 1, c_2 = 2, c_3 = 5$), the right-hand side evaluates to $\lfloor 5/5 \rfloor + \lfloor 1/1 \rfloor + \lfloor 4/2 \rfloor = 4$, whereas the three-coin list $[1, 2, 2]$ represents $\{1, 2, 3, 4, 5\}$ via $1, 2, 1+2, 2+2, 1+2+2$, so $f_5(\mathcal{C}) \le 3 < 4$.

   Both counterexamples and the negation of the claimed bound are formalized on genuine coin sets in `Papers.arxiv_2407_19137` (`CoinPurse.lean`):
   - `counterexample_eq_greedy_coin_purse_123`
   - `counterexample_eq_greedy_coin_purse_125`
   - `not_eq_greedy_coin_purse`

   The intended formula holds with equality when $f_N(\mathcal{C})$ is replaced by the minimum size `greedyCoinPurseSize C N` of a *greedy coin purse*—a list $\ell$ of elements of $\mathcal{C}$ containing at least `greedyRep C m c` copies of every coin $c$ for every $1 \le m \le N$ (`greedyCoinPurseSize_eq_of_finite`). Moreover, the corresponding per-denomination bound `greedyRep_apply_coin_le` and cumulative greedy cost upper bound `grdCost_le_sum_div` hold unconditionally for every coin set $\mathcal{C}$ and every $N \ge 1$.

## Source & Attribution

- **Title**: *Completely greedy coin sets*
- **Author(s)**: Andrew J. Young
- **Copyright**: Copyright © 2024 Andrew J. Young (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.19137 (`arXiv:2407.19137v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, propositions, lemmas, theorems, corollaries, separating examples, and asymptotic bounds in the compiled TeX manuscript (`main.tex`, Sections 1–4) are formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorem axioms or open-conjecture assumptions. In particular, the cited external prerequisites—the Magazine–Nemhauser–Trotter theorem (`thm_opt`), the Kozen–Zaks three-coin greediness criterion (`cor_3pt`), and the asymptotic uniform average cost `1/2` of the infinite binary coin set (`tendsto_totalCost_binaryCoinSet_div`)—are proved unconditionally from first principles.

One statement discrepancy in Section 3, Eq. (1) of `arXiv:2407.19137v1` (which claims a lower bound on the optimal coin purse size $f_N(\mathcal{C})$ that fails even for finite completely greedy and completely unique coin sets) is documented with compiling counterexamples and repaired in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section & Results | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1: Coin sets, representations, greediness, binary coin set | [`Defs.lean`](Papers/arxiv_2407_19137/Defs.lean) | `IsCoinSet`, `IsSubCoinSet`, `IsRep`, `repCost`, `optCost`, `greatestCoin`, `greedyRep`, `grdCost`, `IsGreedy`, `IsTotallyGreedy`, `IsCompletelyGreedy`, `binaryCoinSet` |
| Section 2: Minimal coin purse (`prop_coin_purse`, $N = 99$ example) | [`CoinPurse.lean`](Papers/arxiv_2407_19137/CoinPurse.lean) | `purseSums`, `IsCoinPurse`, `optCoinPurseSize`, `minCoinPurseSize`, `binaryCoinPurse`, `prop_coin_purse`, `prop_coin_purse_real`, `minCoinPurseSize_99`, `isCoinPurse_binary_99` |
| Section 3: Uniqueness, enumeration, counting function | [`Defs.lean`](Papers/arxiv_2407_19137/Defs.lean) | `IsUnique`, `IsTotallyUnique`, `IsCompletelyUnique`, `coin`, `prefixCoinSet`, `coinCount`, `infinite_iff_tendsto_coinCount_atTop`, `coinCount_binaryCoinSet` |
| Section 3: `thm_opt`, `cor_3pt`, separating examples | [`CompleteGreediness.lean`](Papers/arxiv_2407_19137/CompleteGreediness.lean) | `isGreedy_of_ncard_le_two`, `thm_opt`, `cor_3pt`, `cor_3pt_le`, `cor_3pt_real`, `rem_ge_sub_div_of_isGreedy`, `not_isUnique_123`, `isGreedy_12458`, `not_isTotallyGreedy_12458`, `isTotallyGreedy_1357`, `not_isCompletelyGreedy_1357` |
| Section 3: `prop_3pt_gc`, `lemma_bin_lb`, `prop_div_unique`, binary uniqueness | [`CompleteGreediness.lean`](Papers/arxiv_2407_19137/CompleteGreediness.lean) | `prop_3pt_gc`, `prop_3pt_gc_infinite`, `lemma_bin_lb`, `lemma_bin_lb_infinite`, `two_pow_sub_one_le_coin`, `coinCount_le_clog_of_totallyUnique`, `two_pow_sub_two_add_one_le_coin`, `coinCount_le_log_add_two`, `prop_div_unique`, `prop_div_unique_infinite`, `eq_binaryCoinSet_of_greedyRep_le_one_finite`, `eq_binaryCoinSet_of_greedyRep_le_one_infinite` |
| Section 3, Eq. (1): Counterexamples & repaired greedy coin purse bound | [`CoinPurse.lean`](Papers/arxiv_2407_19137/CoinPurse.lean) | `counterexample_eq_greedy_coin_purse_123`, `counterexample_eq_greedy_coin_purse_125`, `not_eq_greedy_coin_purse`, `IsGreedyCoinPurse`, `greedyCoinPurseSize`, `greedyRep_apply_coin_le`, `grdCost_le_sum_div`, `greedyCoinPurseSize_eq_of_finite` |
| Section 4: Cumulative cost, binary coin set asymptotic, quadratic decomposition (Eq. (2)) | [`CostBounds.lean`](Papers/arxiv_2407_19137/CostBounds.lean) | `totalCost`, `intTotalCost`, `totalCost_binaryCoinSet_eq`, `totalCost_binaryCoinSet_pow_sub_one`, `totalCost_binaryCoinSet_bounds`, `tendsto_totalCost_binaryCoinSet_div`, `eq_greedy_quadratic_add`, `eq_greedy_quadratic_mul_sub_one`, `eq_greedy_quadratic` |
| Section 4: `lemma_greedy_oN` & `lemma_prod_sum_lb` | [`ProductSum.lean`](Papers/arxiv_2407_19137/ProductSum.lean) | `two_pow_mul_grdCost_le`, `tendsto_grdCost_div_atTop`, `lemma_greedy_oN`, `ceilRatio`, `ceilSum`, `lemma_prod_sum_lb` |
| Section 4: `lemma_sum_lb` | [`SumLowerBound.lean`](Papers/arxiv_2407_19137/SumLowerBound.lean) | `seqB`, `seqS`, `le_seqS`, `seqS_le_ceilSum`, `log_coin_sub_one_le_seqS`, `max_le_seqS`, `lemma_sum_lb`, `lemma_sum_lb_seqS`, `lemma_sum_lb_eps` |
| Section 4: `theorem_icg_lb` & intended-domain instantiation | [`Asymptotics.lean`](Papers/arxiv_2407_19137/Asymptotics.lean) | `icgRatio`, `frequently_icgRatio_ge`, `theorem_icg_lb`, `theorem_icg_lb_real`, `theorem_icg_lb_natLog`, `binaryCoinSet_theorem_icg_lb` |
