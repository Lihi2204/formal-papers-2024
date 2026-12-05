# Pure Nash Equilibria in Weighted Congestion Games with Complementarities and Beyond (`arXiv:2401.03861v1`)

Lean 4 formalization of Kenjiro Takazawa, *Pure Nash Equilibria in Weighted Congestion Games with Complementarities and Beyond* (`arXiv:2401.03861v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorem axioms or unproved conjecture hypotheses.

## Formalization Notes

This document records statement discrepancies encountered while formalizing Kenjiro Takazawa, *Pure Nash Equilibria in Weighted Congestion Games with Complementarities and Beyond*, `arXiv:2401.03861v1` (https://arxiv.org/abs/2401.03861), in Lean 4 under standard Lean axioms. All equilibrium existence theorems and corollaries proved in Sections 3–4 of `arXiv:2401.03861v1` (Theorems 3.3, 4.1, 4.2 and Corollaries 3.4–3.5) as well as Theorems 2.3, 2.4, 2.6, and 2.7 hold as stated without additional hypotheses (for cited Theorem 2.8, `main.tex:704-706` refers readers to `[FLS17]` without stating `[FLS17]`'s definition of weak monotonicity, and `main.tex:774-775` instead uses Takazawa's Definition 3.1, under which `Papers/arxiv_2401_03861/Complementarities.lean` proves the unweighted matroid complementarity theorem).

### 1. Local Exchange Under Tie-Permitting Weakly Monotone Aggregations (Lemma 3.7, `main.tex:904-985`)

#### Source Statement and Step

In Section 3.2 of `arXiv:2401.03861v1` (`main.tex`, lines 904–914), Lemma 3.7 states that if a feasible strategy profile $\mathbf{S} = (S_1, \dots, S_n)$ in a matroid congestion game $(N, E, (\mathcal{S}_i)_{i \in N}, (c_e)_{e \in E}, g)$ with set-functional costs and complementarities (where $g$ is weakly monotone in the sense of Definition 3.1) is not a pure Nash equilibrium, then some player $i \in N$ admits an *improving local move* $S_i' \in \mathcal{S}_i$, defined in `main.tex:896-902` by $\gamma_i(\mathbf{S}_{-i}, S_i') < \gamma_i(\mathbf{S})$ and $|S_i' \setminus S_i| = 1$.

In the proof (`main.tex:954-968`), Eq. (6) deduces
$$c_{e^*}(N_{e^*}(\mathbf{S})) \preceq_g c_{f^*}(N_{f^*}(\mathbf{S}'))$$
from the single-context inequality
$$g\bigl((c_e(N_e(\mathbf{S})))_{e \in S_i \setminus \{e^*\}},\, c_{e^*}(N_{e^*}(\mathbf{S}))\bigr) \le g\bigl((c_e(N_e(\mathbf{S})))_{e \in S_i \setminus \{e^*\}},\, c_{f^*}(N_{f^*}(\mathbf{S}'))\bigr).$$
By Definition 3.6 (`main.tex:878-888`), $x \preceq_g y$ requires $g(\mathbf{v}', x) \le g(\mathbf{v}', y)$ for *every* $(r - 1)$-tuple $\mathbf{v}' \in \mathbb{R}_+^{r - 1}$, whereas $y \prec_g x$ requires only that $g(\mathbf{v}', y) \le g(\mathbf{v}', x)$ for all $\mathbf{v}'$ with strict inequality at *some* $\mathbf{v}'$. When $g$ is weakly monotone with flat regions—such as the bottleneck aggregation $g(x_1, \dots, x_r) = \max\{x_1, \dots, x_r\}$ of Corollary 3.4—a high-cost resource retained in $S_i \setminus \{e^*\}$ can mask a strict improvement in the exchanged coordinate, giving equality at $\mathbf{v}' = (c_e(N_e(\mathbf{S})))_{e \in S_i \setminus \{e^*\}}$ even when $c_{f^*}(N_{f^*}(\mathbf{S}')) \prec_g c_{e^*}(N_{e^*}(\mathbf{S}))$.

#### Counterexample on Canonical Carriers

Theorem `Papers.arxiv_2401_03861.exists_not_isPureNashEquilibrium_and_not_exists_isImprovingLocalMove` in `Papers/arxiv_2401_03861/LocalExchange.lean` constructs the following explicit instance satisfying all standing assumptions of Section 3 (`GameTheory.IsMatroidStrategyFamily`, `IsWeaklyMonotone`, `IsMonotoneWrt`, coordinatewise `Monotone`, and strictly positive resource costs):

- Players $N = \{0, 1\}$, resources $E = \{0, 1, 2, 3\}$, and strategy spaces $\mathcal{S}_0 = \mathcal{S}_1 = \{B \subseteq E : |B| = 2\}$ (the bases of the uniform matroid $U_{2,4}$ of rank $r = 2$).
- Bottleneck aggregation $g(x_1, x_2) = \max\{x_1, x_2\}$ (`bottleneckAggregation 2`).
- Monotone resource cost functions $c_e(X) = 10|X| + 10$ for $e \in \{0, 1\}$ and $c_e(X) = |X| + 1$ for $e \in \{2, 3\}$.
- Strategy profile $\mathbf{S} = (\{0, 1\}, \{0, 1\})$.

Under $\mathbf{S}$, both players incur cost $\gamma_i(\mathbf{S}) = \max\{30, 30\} = 30$. Deviating to $B = \{2, 3\}$ lowers player $0$'s cost to $\max\{2, 2\} = 2 < 30$, so $\mathbf{S}$ is not a pure Nash equilibrium. However, every local exchange $B \in \mathcal{S}_i$ with $|B \setminus \{0, 1\}| = 1$ retains one element $e_0 \in B \cap \{0, 1\}$ still shared by both players with cost $30$, so $\gamma_i(\mathbf{S}_{-i}, B) = \max\{30, 2\} = 30 = \gamma_i(\mathbf{S})$, and neither player admits a strictly cost-decreasing local move.

#### Formalized Repairs and Impact on Main Theorems

`Papers/arxiv_2401_03861/LocalExchange.lean` formalizes two sharp versions of Lemma 3.7:

1. **Unconditional Brualdi local exchange (`SetFunctionalComplementarityGame.exists_local_exchange_aggLt_of_not_isPureNashEquilibrium`)**: Applying Brualdi's bijective basis-exchange theorem (`Matroid.IsBase.exists_exchange_equiv`) between $S_i \setminus B$ and $B \setminus S_i$ yields—without any additional assumption on $g$—a player $i \in N$ and resources $e^* \in S_i$, $f^* \notin S_i$ such that $T_i = (S_i \setminus \{e^*\}) \cup \{f^*\} \in \mathcal{S}_i$,
   $$c_{f^*}\bigl(N_{f^*}(\mathbf{S}_{-i}, T_i)\bigr) \prec_g c_{e^*}\bigl(N_{e^*}(\mathbf{S})\bigr),$$
   and $\gamma_i(\mathbf{S}_{-i}, T_i) \le \gamma_i(\mathbf{S})$. Because the sorted-potential proof of Theorem 3.3 (`main.tex:1058-1136`) uses Lemma 3.7 solely to obtain a feasible single-element exchange satisfying Eq. (9) (`main.tex:1089-1091`), **Theorem 3.3, Corollary 3.4, Corollary 3.5, and the unweighted matroid complementarity theorem under Takazawa's Definition 3.1 (cf. Theorem 2.8) are proved in full generality with zero extra hypotheses** in `Papers/arxiv_2401_03861/Complementarities.lean`.
2. **Strict-context simultaneous exchange (`SetFunctionalComplementarityGame.exists_isImprovingLocalMove_of_not_isPureNashEquilibrium`)**: Under strict context monotonicity with respect to $\prec_g$ (`IsStrictlyMonotoneWrtPreorder g`, meaning $x \prec_g y \implies \forall \mathbf{v}',\, g(\mathbf{v}', x) < g(\mathbf{v}', y)$, which holds in particular for every $L^p$ aggregation with $p > 0$ via `isStrictlyMonotoneWrtPreorder_lpAggregation`), the simultaneous-exchange proof in `main.tex:917-985` establishes the existence of a strictly cost-decreasing local move $S_i' \in \mathcal{S}_i$ with $|S_i' \setminus S_i| = 1$.

## Source & Attribution

- **Title**: *Pure Nash Equilibria in Weighted Congestion Games with Complementarities and Beyond*
- **Author(s)**: Kenjiro Takazawa
- **Copyright**: Copyright © 2024 Kenjiro Takazawa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.03861 (`arXiv:2401.03861v1`); arXiv cs.GT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical model, definition, lemma, theorem, and corollary stated in `arXiv:2401.03861v1` (Sections 2–4) is formalized inside `namespace Papers.arxiv_2401_03861` on canonical `Mathlib` and `PaperLib` carriers (`Matroid`, `Matroid.IsBase`, `GameTheory.IsNashEquilibriumOn`, `GameTheory.IsExactPotentialOn`, `WithLp`, and `Prod.Lex`) under standard Lean axioms (for cited background Theorem 2.8, `main.tex:704-706` refers readers to `[FLS17]` for `[FLS17]`'s unstated weak-monotonicity predicate and `main.tex:774-775` instead adopts Takazawa's Definition 3.1 `IsWeaklyMonotone`, under which the unweighted matroid complementarity theorem is formalized):

- **Section 2 (Preliminaries, Congestion Games, and Summary of Contributions)**:
  - Matroid strategy families (`GameTheory.IsMatroidStrategyFamily`), Brualdi's simultaneous basis exchange (Lemma 2.1, `matroid_simultaneous_exchange`, `isMatroidStrategyFamily_simultaneous_exchange`), and greedy optimality of sum-minimal matroid bases for bottleneck objectives (Lemma 2.2, `matroid_forall_exists_le_of_finsum_le`, `matroid_sSup_le_of_finsum_le`).
  - Rosenthal's exact potential theorem (`GameTheory.CongestionGame.exists_isPureNashEquilibrium`), Ackermann–Röglin–Vöcking pure Nash equilibrium existence for weighted and player-specific matroid congestion games (Theorems 2.3 and 2.6, `weightedMatroid_exists_isPureNashEquilibrium`, `playerSpecificMatroid_exists_isPureNashEquilibrium`), and set-functional matroid congestion games (Theorem 2.4, `SetFunctionalCongestionGame.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily`).
  - Unweighted congestion games with mixed costs (Theorem 2.7, `MixedCostCongestionGame`, supporting arbitrary nonempty matroid strategy families including rank-0 matroids) and unweighted matroid congestion games with complementarities (`ComplementarityCongestionGame.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily`, proved under Takazawa's Definition 3.1 `IsWeaklyMonotone` via a finite Rosenthal-rank potential over cardinality-only costs rather than `[FLS17]`'s unstated condition in Theorem 2.8, `main.tex:700-716, 774-775`, along with `exists_isPureNashEquilibrium_of_isMonotoneWrt` and `exists_isPureNashEquilibrium_of_monotone`).
- **Section 3 (Weighted and Set-Functional Matroid Congestion Games with Complementarities)**:
  - Symmetric aggregation functions (`IsSymmetricAggregation`), weak monotonicity (Definition 3.1, `IsWeaklyMonotone`), monotonicity of resource cost functions with respect to an aggregation function (Definition 3.2, `IsMonotoneWrt`), bottleneck aggregation (`bottleneckAggregation`), and $L^p$ aggregation (`lpAggregation`, bridged to `PiLp` norms via `lpAggregation_eq_piLp_norm`).
  - Induced total preorder $\preceq_g$ (Definition 3.6, `aggLe`, `aggEquiv`, `aggLt`), local exchange analysis for Lemma 3.7 (`exists_local_exchange_aggLt_of_not_isPureNashEquilibrium`, `exists_isImprovingLocalMove_of_not_isPureNashEquilibrium`, and the bottleneck-tie counterexample `exists_not_isPureNashEquilibrium_and_not_exists_isImprovingLocalMove`; see `## Formalization Notes`), sorted resource-potential vectors $\Phi(\mathbf{S})$ and lexicographic order $\prec_{\mathrm{lex}}$ (Definitions 3.8–3.9, `resourcePotential`, `sortedPotential`, `potentialLt`, `potentialLt_update_of_aggLt_exchange`), and pure Nash equilibrium existence (Theorem 3.3, `SetFunctionalComplementarityGame.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily` and `WeightedComplementarityCongestionGame.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily` under induced set-weight `IsMonotoneWrt` matching Eq. (1), plus global `exists_isPureNashEquilibrium_of_isMonotoneWrt`) together with the bottleneck and $L^p$ corollaries (Corollaries 3.4–3.5, `WeightedComplementarityCongestionGame.exists_isPureNashEquilibrium_bottleneck`, `WeightedComplementarityCongestionGame.exists_isPureNashEquilibrium_lp`, `WeightedComplementarityCongestionGame.exists_isPureNashEquilibrium_lp_of_one_le`).
- **Section 4 (Player-Specific and Set-Functional Congestion Games with Mixed Costs)**:
  - Player-specific congestion games with mixed latency and bottleneck costs (`PlayerSpecificMixedCostCongestionGame`) and pure Nash equilibrium existence for singleton strategy spaces and for matroid strategy spaces (including rank-0 matroids) with $\{0, 1\}$-valued preferences (Theorem 4.1, `exists_isPureNashEquilibrium_of_isSingletonStrategyFamily`, `exists_isPureNashEquilibrium_of_isMatroidStrategyFamily_of_pref_zero_or_one`).
  - Set-functional and weighted congestion games with mixed costs under monotone dependence $b_e = d \circ \ell_e$ (`SetFunctionalMixedCostCongestionGame`, `WeightedMixedCostCongestionGame`, Theorem 4.2, `exists_isPureNashEquilibrium_of_isMatroidStrategyFamily`).

## Module Map

### Shared `PaperLib` Foundations (`namespace GameTheory`)

- `PaperLib/Optimization/GameTheory/ResourceCongestionGame.lean`: Unweighted, weighted resource (`GameTheory.WeightedResourceCongestionGame`), and player-specific atomic congestion games, singleton and matroid strategy families, and Rosenthal's exact potential theorem.
- `PaperLib/Optimization/GameTheory/MatroidCongestionGame.lean`: Basis optimality under single-element weight perturbations and Ackermann–Röglin–Vöcking pure Nash equilibrium existence for player-specific and weighted matroid congestion games.

### Paper Formalization (`namespace Papers.arxiv_2401_03861`)

- `Papers/arxiv_2401_03861.lean`: Top-level umbrella module re-exporting all formalization modules.
- `Papers/arxiv_2401_03861/Defs.lean`: Lemmas 2.1–2.2, set-functional congestion games (`SetFunctionalCongestionGame`), symmetric aggregation functions, Definitions 3.1–3.2 (`IsWeaklyMonotone`, `IsMonotoneWrt`), `bottleneckAggregation`, `lpAggregation`, and `evalSymmetric`.
- `Papers/arxiv_2401_03861/ComplementarityGame.lean`: Unweighted, weighted, and set-functional congestion games with complementarities (`ComplementarityCongestionGame`, `WeightedComplementarityCongestionGame`, `SetFunctionalComplementarityGame`) and canonical embeddings.
- `Papers/arxiv_2401_03861/LocalExchange.lean`: Definition 3.6 (`aggLe`, `aggEquiv`, `aggLt`), improving and local improving moves, bottleneck-tie counterexample to unguarded Lemma 3.7, and both sharp local-exchange formulations.
- `Papers/arxiv_2401_03861/SortedPotential.lean`: Definitions 3.8–3.9 (`resourcePotential`, `sortedPotential`, `potentialLt`), strict lexicographic potential descent under single-element `aggLt` exchanges, and Theorem 2.4 (`SetFunctionalCongestionGame.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily`).
- `Papers/arxiv_2401_03861/Complementarities.lean`: Theorems 2.3, 2.6, and 3.3 (with induced set-weight `IsMonotoneWrt` for weighted games), Corollaries 3.4–3.5, unweighted matroid complementarity under Takazawa's Definition 3.1 (cf. Theorem 2.8, `main.tex:700-716, 774-775, 826-827`), and non-degenerate joint satisfiability witnesses.
- `Papers/arxiv_2401_03861/MixedCosts.lean`: Unweighted, player-specific, set-functional, and weighted mixed-cost congestion games (supporting arbitrary nonempty matroid strategy families including rank-0 matroids), Theorems 2.7, 4.1, and 4.2, and non-degenerate joint satisfiability and rank-0 witnesses.
- `## Formalization Notes`: Formalization notes on Lemma 3.7 under tie-permitting weakly monotone aggregations, its genuine-carrier counterexample, and the two formalized local-exchange repairs.
