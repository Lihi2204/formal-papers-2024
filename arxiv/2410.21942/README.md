# Beating Bellman's Algorithm for Subset Sum (`arXiv:2410.21942`)

Lean 4 (`v4.36.0`) formalization of Karl Bringmann, Nick Fischer, and Vasileios Nakos,
*Beating Bellman's Algorithm for Subset Sum* (`arXiv:2410.21942`). Every algorithm, lemma,
claim, and theorem in `main.tex` is proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
megatheorem axioms.

Sparse nonnegative sumset computation (Lemma 2.2, `lem:sparse-conv`, citing Bringmann–Fischer–Nakos
2022 and Jin–Xu 2024) is modeled cleanly via the `Cslib.FreeM (SumsetOp d)` query-cost monad in
`Defs.lean`, where each sumset query `(A, B, t)` evaluates to the exact Minkowski sum `A + B` and
is charged either the deterministic bound `detConvCost` or the Las Vegas bound `lvConvCost`,
alongside the explicit base-`(t + 1)` reduction `encodeVec`/`decodeVec` from `d`-dimensional
vectors to one-dimensional integers. All combinatorics (Lemma 2.1, Gyarmati–Matolcsi–Ruzsa
Theorem 3.3, Section 4.4 scaling), data structures (`RangeTree`, `CoordPartition`), Reed–Solomon
perfect hashing (`Cslib.IsPerfectHashFamily`), Hoeffding concentration, color-coding, and full
correctness/running-time analyses for Theorems 1.1, 1.2, 1.3, 4.1, and 5.1 are proved from first
principles.

## Source & Attribution

- **Title**: *Beating Bellman's Algorithm for Subset Sum*
- **Author(s)**: Karl Bringmann, Nick Fischer, Vasileios Nakos
- **Copyright**: Copyright © 2024 Karl Bringmann, Nick Fischer, Vasileios Nakos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.21942 (`arXiv:2410.21942`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations reside in `namespace Papers.arxiv_2410_21942` and are exported by the umbrella
module `Papers/arxiv_2410_21942.lean`:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Core definitions (`box`, `prefixRestrict`, `subsetSumsUpTo`, `subsetSumsUpTo1D`, `unboundedSubsetSumsUpTo`, `unboundedSubsetSumsUpTo1D`), base-`(t + 1)` encoding (`encodeVec`/`decodeVec`), `Cslib.FreeM (SumsetOp d)` query-cost model (`detConvCost`, `lvConvCost`), and Bellman's Algorithm 1 (`bellmanAlg`). |
| `Additive.lean` | Lemma 2.1 (`sumset_lower_bound_int`, `sumset_lower_bound_vec`), Theorem 3.3 (`submultiplicativity_sumsets_monoid`, `submultiplicativity_sumsets`), and `smallTarget` sumset-size bounds (`card_sum_small_subsetSums_le`, `card_sum_small_subsetSums_le_exp_mul`, `card_k_fold_unbounded_le`). |
| `RangeTree.lean` | Multi-dimensional `RangeTree`, `buildRangeTree`, `queryRangeTree`, capped orthogonal range reporting `rangeReportCapped`, and counterexample `range_search_not_le_card_C_counterexample` (`main.tex:508`). |
| `CoordPartition.lean` | Coordinate-partitioning structure `CoordPartition`, Properties (1)–(4), and `buildCoordPartition`. |
| `PrefixSumsetCore.lean` | Potential `prefixPhi`, doubling-search budget machinery, Hölder inequality helper `holder_sum_rpow`, and Branch 2 pairwise step `branch2PairStep`. |
| `PrefixSumsetTimed.lean` | Timed recursive execution `prefixSumsetTimed` with soundness, completeness, and cost bounds. |
| `PrefixSumset.lean` | Theorem 4.1 (`prefixSumset_det_theorem`, `prefixSumset_lv_theorem`) in deterministic and Las Vegas variants. |
| `LargeItems.lean` | Reed–Solomon perfect hash family (`rsHashFamily_isPerfectHashFamily` via `Cslib.IsPerfectHashFamily`), Lemma 4.2 (`largeItems_lv_theorem`), and Lemma 3.1 (`largeItems_1d_theorem`). |
| `ColorCoding.lean` | Lemma 4.4 (Hoeffding's inequality, `hoeffding_inequality`), partition helper `partitionPart`, Lemma 4.3 (`smallItems_highDim_prob`), and Lemma 3.2 (`smallItems_1d_prob`). |
| `SubsetSumCore.lean` | Algorithm 3 (`fastSubsetSumRec`, `fastSubsetSumPMF`), trace invariants, depth tail bound, and Lemma 4.5 (`subsetSum_recCalls_prob`). |
| `SubsetSumAnalysis.lean` | Lemma 4.6 (`subsetSum_correctness_prob`) and Lemma 4.7 (`subsetSum_time_prob`). |
| `SubsetSumScaling.lean` | Section 4.4 cardinality scaling bounds (`scaling_card_bound`, `scaling_card_bound_of_ge_two`) and deterministic binary scaling tree (`scaleTreeLevels`, `scaleTreeNodes`). |
| `SubsetSum.lean` | Outer scaling algorithm (`subsetSumScaleRec`, `subsetSumHighDimPMF`, `subsetSum1DPMF`), Theorem 1.3 (`subsetSum_highDim_theorem`), and Theorem 1.1 (`subsetSum_1d_theorem`). |
| `Unbounded.lean` | Counterexample `unbounded_small_items_unclipped_counterexample` (`main.tex:752`), repaired Claim 5.2 (`unbounded_smallItems_claim`), Algorithm 4 (`fastUnboundedRec`, `fastUnbounded1DExec`), Theorem 5.1 (`unbounded_highDim_theorem`), and Theorem 1.2 (`unbounded_1d_theorem`). |
| `Witnesses.lean` | Unconditional non-degenerate joint-hypothesis witnesses instantiating every headline result and counterexample on concrete multi-element intended-domain inputs. |

## Correspondence with `main.tex`

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2410_21942` | Module |
| :--- | :--- | :--- |
| Algorithm 1 (`alg:bellman`, L256–267) | `bellmanAlg`, `bellmanAlg_eval`, `bellmanAlg_cost_le` | `Defs.lean` |
| Theorem 1.1 (`thm:subset-sum`, L286–288) | `subsetSum1DPMF`, `subsetSum_1d_theorem` | `SubsetSum.lean` |
| Theorem 1.2 (`thm:unbounded`, L306–308) | `fastUnbounded1DExec`, `unbounded_1d_theorem` | `Unbounded.lean` |
| Theorem 1.3 (`thm:subset-sum-high-dim`, L315–317) | `subsetSumHighDimPMF`, `subsetSum_highDim_theorem` | `SubsetSum.lean` |
| Lemma 2.1 (`lem:sumset-lower-bound`, L332–340) | `sumset_lower_bound_int`, `sumset_lower_bound_vec` | `Additive.lean` |
| Lemma 2.2 (`lem:sparse-conv`, L344–360) | `SumsetOp`, `SumsetProg`, `detConvCost`, `lvConvCost`, `encodeVec`, `decodeVec` | `Defs.lean` |
| Lemma 3.1 (`lem:large-items`, L388–399) | `largeItems1DLvExec`, `largeItems_1d_theorem` | `LargeItems.lean` |
| Lemma 3.2 (`lem:small-items`, L406–411) | `smallItems_1d_prob` | `ColorCoding.lean` |
| Theorem 3.3 (`thm:submultiplicativity`, L422–432) | `submultiplicativity_sumsets`, `submultiplicativity_sumsets_monoid`, `card_sum_small_subsetSums_le` | `Additive.lean` |
| Algorithm 2 (`alg:subset-sum`, L461–485) | 1D specialization of `fastSubsetSumPMF` / `subsetSum1DPMF` | `SubsetSumCore.lean`, `SubsetSum.lean` |
| Theorem 4.1 (`thm:prefix-sumset-high-dim`, L498–551) | `prefixSumsetDetExec`, `prefixSumset_det_theorem`, `prefixSumsetLvExec`, `prefixSumset_lv_theorem` | `PrefixSumset.lean` |
| Lemma 4.2 (`lem:large-items-high-dim`, L555–573) | `rsHashFamily_isPerfectHashFamily`, `largeItemsLvExec`, `largeItems_lv_theorem` | `LargeItems.lean` |
| Lemma 4.3 (`lem:small-items-high-dim`, L578–583) | `smallItems_highDim_prob`, `exists_smallItems_partition` | `ColorCoding.lean` |
| Lemma 4.4 (Hoeffding's Inequality, L587–608) | `hoeffding_inequality` | `ColorCoding.lean` |
| Algorithm 3 (`alg:subset-sum-high-dim`, L613–637) | `fastSubsetSumRec`, `fastSubsetSumPMF` | `SubsetSumCore.lean` |
| Lemma 4.5 (`lem:subset-sum-rec-calls`, L641–647) | `subsetSum_recCalls_prob` | `SubsetSumCore.lean` |
| Lemma 4.6 (`lem:subset-sum-correctness`, L649–658) | `subsetSum_correctness_prob` | `SubsetSumAnalysis.lean` |
| Lemma 4.7 (`lem:subset-sum-time`, L660–689) | `subsetSum_time_prob` | `SubsetSumAnalysis.lean` |
| Section 4.4 scaling bound (`sec:high-dim:sec:scaling`, L691–706) | `scaling_card_bound`, `scaling_card_bound_of_ge_two`, `subsetSumScaleRec` | `SubsetSumScaling.lean`, `SubsetSum.lean` |
| Algorithm 4 (`alg:unbounded`, L712–738) | `fastUnboundedRec`, `fastUnboundedRec_correct` | `Unbounded.lean` |
| Theorem 5.1 (`thm:unbounded-high-dim`, L741–768) | `unbounded_highDim_theorem` | `Unbounded.lean` |
| Claim 5.2 (`thm:unbounded-high-dim:clm:small-items`, L751–763) | `unbounded_smallItems_claim`, `unbounded_smallItems_claim_of_log` | `Unbounded.lean` |

## Upstream Libraries Used

In addition to `Mathlib`, this formalization reuses:
- `Cslib.Algorithms.Lean.Query.FreeM` (`Cslib.FreeM`) for the sparse-convolution query-cost model in `Defs.lean`.
- `Cslib.Probability.PMF` and `CslibFrontier.Probability.PMF.{Event, EventBind, TotalProbability, Uniform}` plus `CslibFrontier.Probability.Product` for probability bounds in `ColorCoding.lean`, `SubsetSumCore.lean`, `SubsetSumAnalysis.lean`, and `SubsetSum.lean`.
- `CslibFrontier.Foundations.Combinatorics.PerfectHashFamily.Defs` (`Cslib.IsPerfectHashFamily`) for the Reed–Solomon perfect hash family in `LargeItems.lean`.

## Formalization Notes

During formalization of `arXiv:2410.21942`, two intermediate proof claims in the compiled source
required small adjustments; both adjustments leave all main theorems intact and are backed by
compiling counterexamples under standard Lean axioms.

1. **Orthogonal range-search pruning bound in Theorem 4.1's proof (`main.tex:508`, Section 4.1 `sec:high-dim:sec:prefix-sumset`, `arXiv:2410.21942`)**:
   The proof of Theorem 4.1 states that discarding elements of $A$ (resp. $B$) having no partner
   summing into $[0 \dots t]^k$ yields $|A|, |B| \le |C|$ where $C = (A + B) \cap [0 \dots t]^k$.
   In dimension $k \ge 2$, however, many distinct pairs $(a, b)$ can sum to the same vector in $C$:
   as witnessed by `Papers.arxiv_2410_21942.range_search_not_le_card_C_counterexample`
   (`RangeTree.lean`), for every $m \ge 1$ the anti-diagonal sets
   $A = B = \{(r, m - r) : 0 \le r \le m\} \subseteq [0 \dots m]^2$ satisfy the partner condition
   for every element with $|A| = |B| = m + 1$, yet $|(A + B) \cap [0 \dots m]^2| = |\{(m, m)\}| = 1$.
   In the formalization, `rangeReportCapped` (`RangeTree.lean`) replaces this pruning step by a
   capped orthogonal range-reporting query that aborts once the number of reported pairs exceeds
   the current guessing budget, preserving the full unconditional statements of Theorem 4.1
   (`prefixSumset_det_theorem`, `prefixSumset_lv_theorem`) without additional hypotheses.

2. **Clipping and small-parameter details in Claim 5.2 (`thm:unbounded-high-dim:clm:small-items`) and Algorithm 4 (`main.tex:751–763`, Section 5 `sec:unbounded`, `arXiv:2410.21942`)**:
   In Section 5, the claim writes $Z = \mathcal{S}^*(X_S, t)$ for the unclipped $K$-fold sumset
   $Z = \mathcal{S}^*(X_S, t') + \dots + \mathcal{S}^*(X_S, t')$ with
   $t' = \lfloor (1 + 1/K)(t / K) \rfloor$. Because $K \cdot t'$ can exceed $t$, the unclipped
   $K$-fold sumset can strictly exceed $[0 \dots t]^d$: as witnessed by
   `Papers.arxiv_2410_21942.unbounded_small_items_unclipped_counterexample` (`Unbounded.lean`),
   for $d = 1$, $K = 20$, $t = 20^5$, and $X_S = [1]$, all hypotheses of the claim hold yet
   $K \cdot \mathcal{S}^*(X_S, t') \neq \mathcal{S}^*(X_S, t)$. Clipping $Z$ to $[0 \dots t]^d$
   recovers exact equality in `unbounded_smallItems_claim` and `unbounded_smallItems_claim_of_log`
   (`Unbounded.lean`). Correspondingly, `fastUnboundedRec` clips the $K$-fold sumset to
   `box d t`, pads the large-item set with $0$ (`B_L = X_L ∪ {0}`), and chooses $K \ge 4$ so that
   $t' < t$ strictly decreases on every recursive call, proving Theorem 5.1
   (`unbounded_highDim_theorem`) and Theorem 1.2 (`unbounded_1d_theorem`) unconditionally.
