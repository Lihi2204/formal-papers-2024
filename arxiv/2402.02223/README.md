# Largest Bipartite Sub-Matchings of a Random Ordered Matching or a Problem with Socks (`arXiv:2402.02223v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Andrzej Dudek, Jarosław Grytczuk, and Andrzej Ruciński**, *Largest bipartite sub-matchings of a random ordered matching or a problem with socks* (`arXiv:2402.02223`, staged e-print version `arXiv:2402.02223v2`, dated `2024-05-23`).

## Scope

Every compiled definition, claim, lemma, proposition, theorem, corollary, mathematical remark, and concrete benchmark example in `main.tex` (Sections 1–4) is formalized in `Papers/arxiv_2402_02223/` and exported via `Papers/arxiv_2402_02223.lean` inside `namespace Papers.arxiv_2402_02223.OrderedMatching` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms and zero unproved conjecture hypotheses. Open problems posed in Sections 3–4 (Problems 3.1, 4.1, 4.2, 4.3, and 4.4) have their underlying extremal, clique, $r$-partite, and word-persecution invariants formalized together with all proved properties and benchmarks in the text.

## Formalization Notes

Source version formalized: `arXiv:2402.02223` (staged version `arXiv:2402.02223v2`, `2024-05-23`, `main.tex`).

All main theorems, corollaries, claims, and propositions of `arXiv:2402.02223v2` hold as stated. Below we record one proof-step characterization discrepancy encountered when formalizing Section 3, along with its compiling counterexamples and repaired equivalence in `Papers/arxiv_2402_02223/Errata.lean`.

---

### 1. Proposition 3.2: Intermediate Equivalence for $y(M) = n - 1$

- **Source location**: Section 3, proof of Proposition 3.2 (`arXiv:2402.02223v2`).
- **Compiled source statement**:
  > *"We have $y(M)=n-1$ if and only if there is exactly one edge $e\in M$ with both ends in $[n]$, that is, $e\subset[n]$."*
- **Observation**:
  - The $\Rightarrow$ direction holds for all $n \ge 2$ (`OrderedMatching.exists_unique_prefix_edge_of_sockNumber_eq_pred`): every ordered $2$-matching $M$ of $[2n]$ with sock number $y(M) = n - 1$ has a unique edge contained in $[n]$.
  - For $n \ge 3$, the $\Leftarrow$ direction requires an additional boundary condition: having a unique edge $e \subset [n]$ ensures $x_n(M) = n - 2$, so achieving $y(M) = n - 1$ additionally requires either $x_{n-1}(M) = n - 1$ (equivalently, no edge of $M$ lies inside $[n - 1]$, i.e., $n \in e$) or $x_{n+1}(M) = n - 1$ (equivalently, no edge of $M$ lies inside $[2n] \setminus [n + 1]$, i.e., $n + 1$ belongs to the unique edge $e' \subset [2n] \setminus [n]$).
- **Verified counterexamples (`Papers/arxiv_2402_02223/Errata.lean`)**:
  - At $n = 3$, the ordered matching `OrderedMatching.counterexampleM3` ($M = \{\{0, 1\}, \{2, 3\}, \{4, 5\}\}$ in $0$-indexed coordinates on `Fin 6`, Gauss word $AABBCC$) has a unique edge $\{0, 1\}$ inside $\{0, 1, 2\}$ (`OrderedMatching.counterexampleM3_unique_prefix_edge`), yet its sockuence is $(1, 0, 1, 0, 1, 0)$ with sock number $y(M) = 1 \ne 2$ (`OrderedMatching.counterexampleM3_sockNumber_ne`).
  - For every $n \ge 3$, `OrderedMatching.counterexampleFamily n hn` pairs $0 \leftrightarrow 1$, $j \leftrightarrow n - 2 + j$ for $2 \le j < n$, and $2n - 2 \leftrightarrow 2n - 1$, yielding a unique edge inside $[n]$ (`OrderedMatching.counterexampleFamily_card_prefix_edges`) while $y(M) = n - 2 \ne n - 1$ (`OrderedMatching.counterexampleFamily_sockNumber`, `OrderedMatching.counterexampleFamily_sockNumber_ne`).
- **Amended characterization & impact on Proposition 3.2**:
  - `OrderedMatching.sockNumber_eq_pred_iff` and `OrderedMatching.sockNumber_eq_pred_iff_prefix_edges` (`Papers/arxiv_2402_02223/Errata.lean`) establish that for $n \ge 2$, $y(M) = n - 1$ holds if and only if $M$ has a unique edge inside $[n]$ **and** either $[n - 1]$ contains no edge of $M$ or $[2n] \setminus [n + 1]$ contains no edge of $M$.
  - In the remainder of the proof of Proposition 3.2, the case $e \subset [n - 1]$ matches all $n - 1$ elements of $[n + 1] \setminus e$ with $[2n] \setminus [n + 1]$ (which implicitly enforces $(n + 1) \in e'$), giving $\binom{n-1}{2} (n - 1)!$ matchings, while the case $e = \{i, n\}$ ($i \in [n - 1]$) already satisfies $x_{n-1}(M) = n - 1$ and gives $(n - 1)(n)_{n-2}$ matchings. Consequently, the Proposition 3.2 formula $s_{n-1}(n) = (n - 1)^2 (n - 1)!$ is unaffected and holds unconditionally for all $n \ge 1$ (`OrderedMatching.countEq_pred` in `Papers/arxiv_2402_02223/Enumeration.lean`).

## Source & Attribution

- **Title**: *Largest bipartite sub-matchings of a random ordered matching or a problem with socks*
- **Author(s)**: Andrzej Dudek, Jarosław Grytczuk, Andrzej Ruciński
- **Copyright**: Copyright © 2024 Andrzej Dudek, Jarosław Grytczuk, Andrzej Ruciński (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.02223 (`arXiv:2402.02223`, staged version `arXiv:2402.02223v2` dated `2024-05-23`, originally submitted `2024-02-03`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Shared Mathematical Carriers & Infrastructure

All declarations are stated on shared upstream types and probability/combinatorics infrastructure:

- **Partitions & perfect matchings**: `Finpartition` (`Mathlib`), `TauCeti.PerfectMatching`, and `TauCeti.PlanarMatching` (`TauCeti.Combinatorics.Enumerative.PerfectMatching.Pairing`, `TauCeti.Combinatorics.PlanarMatching.DyckWord`).
- **Dyck words, Catalan numbers & word runs**: `DyckWord`, `DyckStep`, and `catalan` (`Mathlib.Combinatorics.Enumerative.DyckWord`, `Mathlib.Combinatorics.Enumerative.Catalan.Basic`), together with `List.leadingRun` and `List.longestRun` (`PaperLib.Combinatorics.Words.RunLength`).
- **Uniform laws & concentration inequalities**: `ProbabilityTheory.uniformOn` and `ProbabilityTheory.cond` (`Mathlib`), `TauCeti.Probability.map_smul_uniformOn_univ`, `Equiv.Perm.uniformMeasure` (`PaperLib.Probability.Combinatorics.RandomPermutation.Basic`), McDiarmid's permutation Azuma–Hoeffding inequality `ProbabilityTheory.perm_azuma_hoeffding` (`PaperLib.Probability.Concentration.UniformPermutation`), and the finite-space Hoeffding MGF bound `ProbabilityTheory.finset_exp_mul_sub_mean_le` (`PaperLib.Probability.Concentration.UniformSubset`).

## Module Guide & Source Correspondence

All paper-specific declarations reside in `namespace Papers.arxiv_2402_02223.OrderedMatching`:

| Module | Contents & Key Declarations | Source Section / Results |
|:--- |:--- |:--- |
| `Defs.lean` | `OrderedMatching r n`, `equivPerfectMatching`, `MulAction` of `Equiv.Perm (Fin (r * n))`, `chopPerm`, exact counts `card_orderedMatching` & `card_orderedMatching_two`, `uniformMeasure r n`, `map_chopPerm_uniformMeasure` | §1, §2 |
| `Sockuence.lean` | `prefixFinset`, `crossingEdges`, `sockuence`, `avgSockuence`, `sockNumber`, `IsBipartiteSubmatching`, `IsAlignment`, `IsNesting`, `IsCrossing`, `pattern_trichotomy`, `isBipartiteSubmatching_iff_no_alignment`, `sockNumber_eq_max_bipartiteSubmatching`, `sockNumber_eq_self_iff_isBipartiteSubmatching` | §1, §3 |
| `EdgeLength.lean` | `edgeLength`, `edgeLength_eq_sum_gap`, `totalLength`, `avgLength`, double-counting identity `sum_sockuence_eq_totalLength`, `avgLength_eq_mul_avgSockuence`, benchmarks `exampleMatchingA` (`ABBCAC`), `exampleMatchingB` (`ABCBAC`), `exampleMatchingC` (`AABCDDDCBCBA`) | §1 |
| `Expectation.lean` | Single-edge law `uniformMeasure_real_mem_parts`, Claim 2.1 (`integral_sockuence`, `integral_sockuence_two`, `integral_sockuence_eq_mul_one_sub`), expectations `integral_avgSockuence`, `integral_avgSockuence_two`, `integral_avgLength`, `integral_avgLength_two` | §1 (Theorems 1.1 & 1.3; Corollaries 1.1 & 1.2), §2 (Claim 2.1) |
| `PrefixBounds.lean` | Ratio bounds `integral_sockuence_ge` & `integral_sockuence_le`, Bernoulli-inequality maximum `sub_div_pow_le_rpow_max`, `integral_sockuence_le_max_add`, `optimalPrefix`, `integral_sockuence_optimalPrefix_ge` | §2 (Equations (1)–(2)) |
| `Concentration.lean` | `isPermSwapLipschitz_sockuence`, `isPermSwapLipschitz_avgSockuence`, `perm_azuma_hoeffding_matching`, Theorems 1.1 & 1.3 (`avgSockuence_two_tendsto_aas`, `avgSockuence_tendsto_aas`), Corollaries 1.1 & 1.2 (`avgLength_two_tendsto_aas`, `avgLength_tendsto_aas`), Theorems 1.2 & 1.4 (`sockNumber_two_tendsto_aas`, `sockNumber_tendsto_aas`), $r = 3$ specializations (`avgSockuence_three_tendsto_aas`, `sockNumber_three_tendsto_aas`) | §1 (Theorems 1.1–1.4; Corollaries 1.1–1.2), §2 (Lemma 2.1, Equations (3)–(4)) |
| `DyckTrace.lean` | `dyckStep`, `dyckTrace`, `dyckPrefixHeight`, `dyckHeight`, `sockuence_eq_dyckPrefixHeight`, `sockNumber_eq_dyckHeight`, `alternatingRunPairs`, `runBlocksProduct`, `dyckRunMultiplicity`, `card_matching_with_dyckTrace_eq`, benchmark `exampleMatchingD` (`ABCCDBDA`, multiplicity `18`) | §3 |
| `CatalanSubfamilies.lean` | `IsCrossingFree`, `equivPlanarMatching`, `existsUnique_isCrossingFree_of_dyckTrace`, `card_isCrossingFree` (`catalan n`), `IsNestingFree`, `fifoMatchingOfDyckWord`, `existsUnique_isNestingFree_of_dyckTrace`, `card_isNestingFree` (`catalan n`) | §3 |
| `DyckConcentration.lean` | `uniformDyckMeasure`, `map_dyckTrace_cond_isCrossingFree`, `map_dyckTrace_cond_isNestingFree`, `dyckHeight_tendsto_aas`, `sockNumber_cond_isCrossingFree_tendsto_aas`, `sockNumber_cond_isNestingFree_tendsto_aas` | §3 (Remark 3.1) |
| `Errata.lean` | Counterexamples `counterexampleM3` & `counterexampleFamily`, valid direction `exists_unique_prefix_edge_of_sockNumber_eq_pred`, sharp equivalences `sockNumber_eq_pred_iff` & `sockNumber_eq_pred_iff_prefix_edges` | §3 (Proposition 3.2, proof step) |
| `Enumeration.lean` | `countLe`, `countEq`, `countEq_one` ($s_1(n) = 1$), `countEq_self` ($s_n(n) = n!$), `longestRun_le_two_of_sockNumber_le_two`, Proposition 3.1 (`countLe_two_one`, `countLe_two_succ`, `countLe_two`, `countEq_two`), Proposition 3.2 (`countEq_pred`) | §3 (Propositions 3.1 & 3.2) |
| `Patterns.lean` | `standardizeSubmatching`, `ContainsMatching`, `IsFamilyFree`, `exFamily`, `patternOfPair`, `IsPClique`, `zClique`, `card_rPattern` ($\frac{1}{2}\binom{2r}{r}$), `patternAABB`/`patternABBA`/`patternABAB`, `zClique_two_patterns_eq_sockNumber`, `exFamily_patternAABB_eq_sockNumber` | §4 (Problems 4.1 & 4.2) |
| `CollectablePatterns.lean` | `IsCollectable`, `zClique_bounded_of_not_isCollectable`, `patternAABABB`, `not_isCollectable_patternAABABB`, `not_isCollectable_three_iff`, `isCollectable_three_iff`, `IsRPartitePattern`, `rPartitePatterns`, `card_rPartitePatterns` ($2^{r-1}$), `rPartitePatterns_three`, `isCollectable_of_mem_rPartitePatterns` | §4 (Problem 4.3) |
| `Persecution.lean` | `IsOrderIsoWord`, `persecuteWord`, `persecutionMax`, `toGaussWord`, `persecuteWord_example` & `persecutionMax_example` (`ABA` in `ABCADBCDA`), `length_persecuteWord_replicate_take_toGaussWord`, `persecutionMax_replicate_toGaussWord`, `length_persecuteWord_take_toGaussWord`, `persecutionMax_toGaussWord` | §1, §4 (Problem 4.4) |
