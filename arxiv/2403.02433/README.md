# Connections between Bressan's Mixing Conjecture, the Branched Optimal Transport and Combinatorial Optimization (`arXiv:2403.02433v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bohan Zhou's paper *Connections between Bressan's Mixing Conjecture, the Branched Optimal Transport and Combinatorial Optimization* (`arXiv:2403.02433v1`). Every result in this formalization is proved under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), with zero `sorry`s and zero custom axioms.

## Formalization Notes

### Lemma 2.1 (`Bressan.tex`) and Problem 1 (`OT.tex`): Large-Scale Omission in `arXiv:2403.02433v1`

In `Bressan.tex` (lines 56–69), a density $\rho_0 : [0, 1] \to \{0, 1\}$ is defined to be $\kappa$-mixed at scale $\varepsilon$ if $0 < \kappa < 1$ and
$$
\kappa\varepsilon \le \int_y^{y+\varepsilon} \rho_0(x)\,dx \le (1-\kappa)\varepsilon \qquad \forall y \in [0, 1-\varepsilon].
$$
Lemma 2.1 (`Bressan.tex:63–69`) states without any upper bound on $\varepsilon$ that every sorting plan for $\rho_0$ satisfies
$$
\sum_{i=0}^{n-1} C(\rho_i, \rho_{i+1}) \ge C(\kappa)\lvert\log\varepsilon\rvert.
$$
As written without a small-scale bound on $\varepsilon$, this inequality fails whenever $\varepsilon$ is close to $1$ while $\kappa$ is small enough that the sorted terminal profile $\rho_T$ itself satisfies the $\kappa$-mixing inequality.

#### Explicit Counterexample

Take $\kappa = \frac{1}{3}$, $\varepsilon = \frac{3}{4}$, and $\rho_0 = \rho_T$ with white mass $m = \frac{1}{2}$ (i.e., `terminalDensity (1 / 2)`, equal to $0$ on $(0, \frac{1}{2})$ and $1$ on $(\frac{1}{2}, 1)$). For every $y \in [0, \frac{1}{4}]$:
- $y + \frac{3}{4} \in [\frac{3}{4}, 1]$, so $\int_y^{y + 3/4} \rho_0(x)\,dx = (y + \frac{3}{4}) - \frac{1}{2} = y + \frac{1}{4}$.
- Since $0 \le y \le \frac{1}{4}$, we have $\frac{1}{4} = \frac{1}{3}\cdot\frac{3}{4} \le y + \frac{1}{4} \le \frac{1}{2} = (1 - \frac{1}{3})\cdot\frac{3}{4}$.

Thus $\rho_0$ satisfies `IsKappaMixed ρ₀ (1 / 3) (3 / 4)` (the geometric mixing condition in `Bressan.tex`), yet the empty sorting plan (`steps = []`, valid because $\rho_0 = \rho_T$) sorts $\rho_0$ with total cost $0$, whereas $C(\kappa)\lvert\log\varepsilon\rvert > 0$ for any positive constant $C(\kappa) > 0$. The same counterexample witnesses the identical large-$\varepsilon$ omission in Problem 1 (`OT.tex`).

#### Repair in the Formalization

The paper's proof (`Bressan.tex:85, 129`) uses a small-scale regime in which $1 - m \ge \kappa / 2 > \varepsilon$ and $|\log \varepsilon|$ dominates $\log(1/\kappa)$. Accordingly, `bressan_one_dim_lower_bound`, `monge_sorting_lower_bound` (`Papers/arxiv_2403_02433/Bressan1D.lean`), and `parentTransportGraph_cost_lower_bound` (`Papers/arxiv_2403_02433/BranchedTransport.lean`) explicitly include the small-scale hypothesis `ε ≤ κ / 4` (proved unconditionally under standard Lean axioms with explicit positive constant `bressanLowerConstant κ = κ ^ 3 / (24 * Real.log 2)`). A compiling formal verification of the large-$\varepsilon$ counterexample is provided by `bressan_large_eps_counterexample` in `Papers/arxiv_2403_02433/ErrataCounterexamples.lean`.

## Source & Attribution

- **Title**: *Connections between Bressan's Mixing Conjecture, the Branched Optimal Transport and Combinatorial Optimization*
- **Author(s)**: Bohan Zhou
- **Copyright**: Copyright © 2024 Bohan Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.02433 (`arXiv:2403.02433v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

The formalization covers all definitions, examples, lemmas, optimization formulations, and main enumeration theorems across Sections 2–5 of `arXiv:2403.02433v1`:

1. **1D Book-Shifting & Bressan's Mixing Lower Bound (`Bressan.tex`, Section 2)**:
   - Binary densities $\rho : [0, 1] \to \{0, 1\}$, sorted terminal configuration $\rho_T$, elementary right-moving white / left-moving black transpositions with cost $a + b$, finite sorting plans, and geometric $\kappa$-mixing at scale $\varepsilon$.
   - Complete proof of Bressan's 1D lower bound (`bressan_one_dim_lower_bound`): for any $\kappa$-mixed binary density at small geometric mixing scale $\varepsilon \le \kappa / 4$, every sorting plan has total cost at least $C(\kappa) |\log \varepsilon|$ with $C(\kappa) = \kappa^3 / (24 \log 2) > 0$.
   - Note that Bressan's overarching conjecture regarding the existence of sorting plans achieving the $O(|\log \varepsilon|)$ upper bound in general remains an open problem in the source paper and is not asserted as an axiom.

2. **Monge Optimal Transport Formulation (`OT.tex`, Section 3)**:
   - Piecewise-translation flow maps $T_{k+1}$ associated with elementary transpositions, Lebesgue measure preservation (`elementaryMap_measurePreserving`), density pushforward (`elementaryMap_pushforward_density`), indicator displacement cost identity $\int_0^1 \mathbf{1}_{x \neq T_{k+1}(x)}\,dx = a + b$ (`integral_indicator_elementaryMap_ne`), equality of the multi-step Monge functional $M(T^{(k)})$ with cumulative sorting cost (`SortingPlan.mongeCost_eq_totalCost`), and the lower bound $M(T^{(k)}) \ge C(\kappa)|\log \varepsilon|$ (`monge_sorting_lower_bound`).

3. **Branched Optimal Transport Formulation (`BOT.tex`, Section 4)**:
   - Discrete alternating stack representation (`AlternatingSeries`), elementary series merges (`AlternatingSeries.mergeAt`), and verification on `(5, -1, 1, -5)` that reverse black-white swapping has cost `14` whereas every forward sorting plan has cost `17` (`remark_reverse_operation_cheaper`).
   - Worked five-stack example (Example 4.1) verifying both the step-by-step series reduction cost `142` (`exampleEg1_series_cost_eq`) and the induced family-tree cost `142` (`exampleEg1_tree_cost_eq`).
   - Collinearly ordered metric spaces (`CollinearOrderedMetric`), directed transport graphs satisfying Kirchhoff's flow conservation law (`TransportGraph`), construction of subtree-mass transport graphs from parent functions (`parentTransportGraph`), equality of branched transport cost with the rearranged tree cost (`parentTransportGraph_cost_eq`), and the $C(\kappa)|\log \varepsilon|$ branched transport lower bound (`parentTransportGraph_cost_lower_bound`).

4. **Combinatorial Rooted-Tree Formulation & Catalan Enumeration (`Combinatorics.tex`, Section 5)**:
   - Rooted parent functions on `Fin N` (`IsParentFunction`), recursive generation depth (`generationDepth`), non-crossing admissibility (`IsAdmissibleParent`, `admissibleParentSet`), and the four-vertex crossing counterexample (`exampleN4Parent`, `exampleN4_not_admissible`, `exampleN4_no_seriesSortingPlan`).
   - Equivalence between discrete series sorting plans and non-crossing admissible parent trees (`admissibleParent_iff_exists_seriesSortingPlan`), tree cost rearrangement identity (`treeFlowEdgeCost_eq_rearranged`), rooted-tree minimization (`rootedTreeMinCost`), consecutive-children subtree restriction (`consecutive_children_subparent`), injectivity of generation depth (`generationDepth_injective`), root-image invariance (`extendedParentSet_card_eq`), and Catalan enumeration $\#(\mathcal{P}_N) = C_{N-1} = \frac{1}{N}\binom{2N-2}{N-1}$ (`admissibleParentSet_card_eq_catalan`, `admissibleParentSet_card_eq_choose`).

## Module Map

- [`Papers/arxiv_2403_02433/Bressan1D.lean`](Papers/arxiv_2403_02433/Bressan1D.lean): 1D book-shifting densities, elementary transpositions, Monge flow maps, and Bressan's $C(\kappa)|\log \varepsilon|$ lower bound.
- [`Papers/arxiv_2403_02433/Combinatorics.lean`](Papers/arxiv_2403_02433/Combinatorics.lean): parent functions, generation depth, non-crossing admissibility, subtree restriction, depth injectivity, root-image invariance, and Catalan enumeration.
- [`Papers/arxiv_2403_02433/BranchedTransport.lean`](Papers/arxiv_2403_02433/BranchedTransport.lean): alternating-series sorting plans, equivalence with non-crossing parent trees, tree cost rearrangement, worked five-stack example (`142`), and branched optimal transport graphs with Kirchhoff flow conservation.
- [`Papers/arxiv_2403_02433/ErrataCounterexamples.lean`](Papers/arxiv_2403_02433/ErrataCounterexamples.lean): compiling counterexample witness for the omitted small-scale bound on $\varepsilon$ in `Bressan.tex` Lemma 2.1 and `OT.tex` Problem 1.
- `## Formalization Notes`: formalization notes on source statements.
