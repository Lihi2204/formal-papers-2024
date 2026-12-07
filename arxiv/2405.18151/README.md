# Tree Coloring: Random Order and Predictions (`arXiv:2405.18151`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Tree Coloring: Random Order and Predictions* by Fabian Frei,
Matthias Gehnen, Dennis Komm, Rastislav Královič, Richard Královič, Peter Rossmanith,
and Moritz Stocker (`arXiv:2405.18151`).

All 13 compiled claims in `main.tex` (2 claims, 4 lemmas,
1 proposition, and 6 theorems) are formalized and proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero
custom or megatheorem axioms.

## Source & Attribution

- **Title**: *Tree Coloring: Random Order and Predictions*
- **Author(s)**: Fabian Frei, Matthias Gehnen, Dennis Komm, Rastislav Královič, Richard Královič, Peter Rossmanith, Moritz Stocker
- **Copyright**: \Copyright{CC-BY}
- **Source**: https://arxiv.org/abs/2405.18151 (`arXiv:2405.18151v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All declarations live in `namespace Papers.arxiv_2405_18151` and are re-exported from
`Papers.arxiv_2405_18151`. Throughout, `log` in the source paper denotes the base-2
logarithm (`Real.logb 2`), colors are 1-indexed positive integers (`1 ≤ c v`), and
predictions are 1-bit vertex advice maps `p : V → Fin 2` compared against a proper
2-coloring `pStar : G.Coloring (Fin 2)` via `errorCount p pStar`.

| Source Item (`main.tex`) | Lean Declaration | Summary |
| :--- | :--- | :--- |
| Lemma `lem1` (`main.tex:202–206`) | `lemma_firstFit_prob_ge` | `Prob[∃ v, c(v) ≥ ℓ] ≤ n² / ℓ!` for `FirstFit` on trees |
| Claim `thm:claim2` (`main.tex:214–216`) | `claim_firstFit_increasing_path` | Color `≥ ℓ` implies an arrival-increasing path of `≥ ℓ` vertices |
| Lemma `lem2` (`main.tex:235–239`) | `lemma_stirling_factorial_lower` | `s! ≥ n^{c(1 - log₂ e / e)} ≥ n²` for `s ≥ c · log₂ n / log₂ log₂ n`, `n ≥ 3` |
| Theorem `thm:det_up` (`main.tex:251–256`) | `theorem_firstFit_expected_colors` | `𝔼[FirstFit] ≤ c · (log₂ n / log₂ log₂ n) + 3` for trees with `n ≥ 3` |
| Claim `claimfactorial` (`main.tex:267–270`) | `claim_factorial_tail` | `∑_{i ≥ s} 1 / i! ≤ 2 / s!` for `s ≥ 1` |
| Theorem (`main.tex:349–356`) | `theorem_adviceFirstFit_trees` | `AdviceFirstFit` on trees: optimal for `k = 0`, `≤ log₂ k + 3` (`k ≥ 1`), `≤ log₂ n + 3 - log₂ 3` (`≤ log₂ n + 1.4151`) |
| Theorem `thm:lowerbound` (`main.tex:429–433`) | `theorem_consistent_tree_lower_bound`, `theorem_consistent_tree_lower_bound_cofinal` | No consistent algorithm uses `< log₂ n + 3 - log₂ 3` colors on all trees |
| Theorem `thm:biperror` (`main.tex:511–513`) | `theorem_adviceCBip_error_bound`, `adviceCBip_zero_errors_optimal_of_exists_adj` | `AdviceCBip` on bipartite graphs: optimal for `k = 0`, `≤ 2 log₂ k + 4` (`k ≥ 1`) |
| Theorem `thm:bipcolors` (`main.tex:555–560`) | `theorem_adviceCBip_vertex_bound` | `AdviceCBip` uses `≤ 2 log₂ n - 1.64` colors on bipartite graphs with `n ≥ 1500` |
| Proposition (`main.tex:603–608`) | `proposition_cbip_and_lower_bound`, `cbip_vertex_bound_asymptotic` | `CBip` uses `≤ 2 log₂ n - 1.999` colors (`n ≥ 5770`, `≤ 2 log₂ n - 2 + ε` asymptotically); no consistent algorithm beats `CBip` on all bipartite graphs |
| Lemma `lmErrorsToColors` (`main.tex:649–652`) | `lemma_parityFirstFit_errors_to_colors` | Color `≥ ℓ` in `ParityFirstFit` implies an arrival-increasing path with `≥ ⌊(ℓ - 1) / 4⌋` erroneous vertices |
| Lemma `lem3` (`main.tex:669–672`) | `lemma_parityFirstFit_prob_ge` | `Prob[∃ v, c(v) ≥ ℓ] ≤ k² / ⌊(ℓ - 3) / 4⌋!` for `ℓ ≥ 7` |
| Theorem (`main.tex:700–705`) | `theorem_parityFirstFit_expected_colors`, `parityFirstFit_zero_errors_optimal`, `parityFirstFit_numColors_le_four_mul_errors_add_four` | `𝔼[ParityFirstFit] ≤ 4c · (log₂ k / log₂ log₂ k) + 71` for `k ≥ 3` (optimal for `k = 0`, `≤ 4k + 4` deterministically for all `k`) |

### Domain Conventions

- **Log-log domain guards (`n ≥ 3`, `k ≥ 3`)**: `Real.logb 2 (Real.logb 2 x)` is strictly
  positive precisely for `x > 2`, so `lemma_stirling_factorial_lower`,
  `theorem_firstFit_expected_colors`, and `theorem_parityFirstFit_expected_colors` carry
  the natural domain guard `3 ≤ n` / `3 ≤ k`. For `k = 0` and small `k`, companion
  theorems (`parityFirstFit_zero_errors_optimal` and
  `parityFirstFit_numColors_le_four_mul_errors_add_four`) give exact optimality and the
  deterministic bound `≤ 4k + 4`.
- **Zero-error optimality on bipartite graphs**: In `theorem_adviceCBip_error_bound`,
  when `errorCount p pStar = 0`, `AdviceCBip` uses exactly `(Finset.univ.image pStar).card ≤ 2`
  colors, matching `G.chromaticNumber` whenever `pStar` is an optimal coloring of `G`
  (automatic whenever `G` has at least one edge, as in
  `adviceCBip_zero_errors_optimal_of_exists_adj`, or `Fintype.card V ≤ 1`).

## Module Structure

- `Papers/arxiv_2405_18151.lean`: umbrella module re-exporting all submodules.
- `Papers/arxiv_2405_18151/Defs.lean`: core definitions (`mexPos`, `adviceColor`,
  `parityColor`, `mexParity`, `numColors`, `errorCount`, `randomOrderProb`,
  `randomOrderExpect`, `firstFitColor`, `adviceFirstFitColor`, `cbipColor`,
  `adviceCBipColor`, `parityFirstFitColor`, and `OnlinePredictionAlgorithm`).
- `Papers/arxiv_2405_18151/AnalyticBounds.lean`: factorial tail sum (`Claim`), Stirling
  lower bound (`Lemma`), and explicit logarithmic numerical inequalities.
- `Papers/arxiv_2405_18151/Locality.lean`: induced arrival orderings and prefix-closed
  component locality for `AdviceFirstFit`, `CBip`, and `AdviceCBip`.
- `Papers/arxiv_2405_18151/RandomOrder.lean`: Section 2 random-order analysis of
  `FirstFit` on trees.
- `Papers/arxiv_2405_18151/TreePredictionsUpper.lean`: Section 3.1.1 upper bounds for
  `AdviceFirstFit` on trees.
- `Papers/arxiv_2405_18151/TreePredictionsLower.lean`: Section 3.1.2 matching lower bound
  for consistent online prediction algorithms on trees.
- `Papers/arxiv_2405_18151/BipartitePredictions.lean`: Section 3.2 bounds for
  `AdviceCBip` and `CBip` on bipartite graphs.
- `Papers/arxiv_2405_18151/RandomOrderPredictions.lean`: Section 4 random-order analysis
  of `ParityFirstFit` on trees, plus concrete consistency and non-vacuity witnesses
  (`adviceFirstFitAlg`, `adviceCBipAlg`, `witness_firstFit_path5`,
  `witness_parityFirstFit_path5`, `witness_consistent_lower_bounds`).
