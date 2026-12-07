# Endhered patterns in matchings and RNA (`arXiv:2404.18802`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, exact enumeration theorems, generating functions, asymptotic laws, RNA secondary structure models, and RNA shape reductions from Célia Biane, Greg Hampikian, Sergey Kirgizov, and Khaydar Nurligareev, *Endhered patterns in matchings and RNA* (`endhered-first-revision.tex`).

## Formalization Notes

Notes on source statement discrepancies encountered while formalizing `endhered-first-revision.tex` (`arXiv:2404.18802`).

### 1. Typographical upper bound in Definition 2.1

- **Compiled location**: `endhered-first-revision.tex:537–544` (Section 2.1, Definition 2.1).
- **Source statement**: For a matching $\mu = \mu_1\ldots\mu_{2n}$ of size $n$ (on $2n$ vertices) and an endhered pattern $\pi = \pi_1\ldots\pi_p$ of size $p$, Definition 2.1 writes:
  > "We say that a matching $\mu = \mu_1\ldots\mu_{2n}$ *contains* an endhered pattern $\pi = \pi_1\ldots\pi_p$ at position $(i+1,j+1)$, where $i \geqslant 0$ and $i+p \leqslant j \leqslant n-p$, if $\mu_{s+i} = \pi_s^{-1} + j$, $s = 1, \ldots, p$."
- **Note**: The upper bound on $j$ is printed as $j \leqslant n - p$ rather than $j \leqslant 2n - p$. Because $\mu$ has $2n$ vertices, the $p$ ending positions $j + 1, \ldots, j + p$ belong to $\{1, \ldots, 2n\}$ iff $j + p \leqslant 2n$, i.e., $j \leqslant 2n - p$. Requiring $j \leqslant n - p$ restricts ending positions to $\{1, \ldots, n\}$ and rules out valid pattern occurrences in the second half of the matching.
- **Formal counterexample under all standing hypotheses**: For $n = 2$ and $p = 2$, the permutational matching `ofPerm pattern21` on `Fin (2 * 2)` (`(0, 3)` and `(1, 2)` in 0-indexed coordinates, or `(1, 4)` and `(2, 3)` in 1-indexed coordinates) satisfies $a_{2,1}(21) = 1$ (proved in `Papers.arxiv_2404_18802.occurrenceCount_ofPerm_pattern21` and `Papers.arxiv_2404_18802.patternDist_pattern21_two_one`). Under the literal predicate `Papers.arxiv_2404_18802.HasOccurrenceLiteral` (`i + p ≤ j` and `j + p ≤ n`), `i + 2 ≤ j ≤ 2 - 2 = 0` is impossible, proved by:
  - [`Papers.arxiv_2404_18802.not_hasOccurrenceLiteral_ofPerm_pattern21`](Papers/arxiv_2404_18802/Basic.lean) (`¬ ∃ i j : ℕ, HasOccurrenceLiteral (ofPerm pattern21) pattern21 i j`).
- **Repair adopted**: [`Papers.arxiv_2404_18802.HasOccurrence`](Papers/arxiv_2404_18802/Basic.lean) uses the intended condition `i + p ≤ j` and `j + p ≤ 2 * n`. With this bound, all enumeration, symmetry, generating-function, asymptotic, and RNA theorems in the paper hold unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Endhered patterns in matchings and RNA*
- **Author(s)**: Célia Biane, Greg Hampikian, Sergey Kirgizov, Khaydar Nurligareev
- **Copyright**: Copyright © 2025 Célia Biane, Greg Hampikian, Sergey Kirgizov, Khaydar Nurligareev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.18802 (`arXiv:2404.18802v4`); DOI: https://doi.org/10.1089/cmb.2024.0658; J. Comput. Biol., vol. 32, N1, P. 28-46 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Theoretical coverage**: All mathematical definitions, bijections, symmetries, recurrences, closed-form counts, Tables 1–3, generating functions, asymptotic equivalents, Poisson limit law, Waterman–Ponty characterization, extended dot-bracket stack conversion, Rødland/Giegerich–Voss–Rehmsmeier RNA shape reduction, Motzkin enumeration of single-bracket RNA shapes, and containment-avoidance / survival theorems in the compiled paper are formalized.
- **Concrete structural examples & empirical dataset boundary**: Every specific structural example printed in the paper—Figures 1, 13, and 14, the Section 3 RNA shape example `..(((.((..(((....))).(((.....))))))))..`, and PDB entries `4M4O`, `5U3G`, `7K16` (for both `x3DNA-DSSR` and `FR3D-python` representations and their RNA shapes)—is verified in Lean. Aggregate dataset counts across the external 933-structure PDB corpus (Table 4 totals and the scatter plot in Figure 15) depend on external biological database files not included in the paper's LaTeX source and are therefore outside the self-contained mathematical scope.
- **Formalization notes**: One minor typographical upper-bound slip (`j ≤ n - p` instead of `j ≤ 2n - p`) in Definition 2.1 is documented and disproved with a concrete counterexample in `## Formalization Notes`.

## Canonical Shared Carriers

- Perfect matchings and planar (non-crossing) matchings: `TauCeti.PerfectMatching` on `Fin (2 * n)` (`TauCeti.Combinatorics.Enumerative.PerfectMatching`: `(2n - 1)‼` cardinality, `ofInvolutive`, `extend`, `restrict`), `Equiv.Perm.IsNoncrossingMatching` (`TauCeti.Combinatorics.ChordDiagram`), `TauCeti.PlanarMatching` and `TauCeti.PlanarMatching.append` (`TauCeti.Combinatorics.PlanarMatching.{Basic,Glue}`), and `TauCeti.PlanarMatching.{nest,IsIrreducible,firstArcEquiv}` (`PaperLib.Combinatorics.PlanarMatching.{Nesting,DyckWord}`).
- Motzkin numbers and generating function: `Nat.motzkin` and `PowerSeries.motzkinSeries` (`PaperLib.Combinatorics.Enumerative.Motzkin`).
- Permutations, asymptotic equivalents, Stirling sequence, Poisson measure, and formal power series from `Mathlib` (`Equiv.Perm`, `Asymptotics.IsEquivalent`, `Stirling.stirlingSeq`, `ProbabilityTheory.poissonMeasure`, `PowerSeries.subst`).

## Module Map

All declarations reside strictly in `namespace Papers.arxiv_2404_18802`, re-exported by [`Papers/arxiv_2404_18802.lean`](Papers/arxiv_2404_18802/):

- [`Basic.lean`](Papers/arxiv_2404_18802/Basic.lean) (Section 2.1): `(2n - 1)‼` matching count, starting/ending points, `IsEndheredPattern`, `endheredPatternEquiv`, canonical size-2/size-3 patterns, `HasOccurrence`, `occurrenceCount`, `patternDist`, `jointPatternDist`, `WilfEquiv`, and the `HasOccurrenceLiteral` formalization note witness (`not_hasOccurrenceLiteral_ofPerm_pattern21`).
- [`Twist.lean`](Papers/arxiv_2404_18802/Twist.lean) (Section 2.2): run reversal `runRevPerm`, `leftTwist`, `rightTwist`, `permComplement`, `permReverse`, joint and marginal equidistribution (Lemma 2.4, Corollary 2.6), and the size-2 (`{12, 21}`) and size-3 (`{123, 321}`, `{132, 213, 231, 312}`) equidistribution classes.
- [`Size2Enum.lean`](Papers/arxiv_2404_18802/Size2Enum.lean) (Section 2.3): `insertArcEquiv`, exact recurrences for `a_{n,k}(21)` and `a_{n,k}(12)` (Theorem 2.8), `a_{n,k} = C(n - 1, k) * a_{n - k, 0}` (Lemma 2.9), second-order recurrences (Corollaries 2.10 & 2.12), inclusion-exclusion formula (Lemma 2.13), and Table 1 verification (`table1_values`, `table1_extended_values`).
- [`Size2Asymptotics.lean`](Papers/arxiv_2404_18802/Size2Asymptotics.lean) (Sections 2.3–2.4): bivariate EGF `B(z, u)` (Lemma 2.14), Stirling row asymptotics (Theorem 2.16), `ProbabilityTheory.poissonMeasure (1 / 2)` limit law (Corollary 2.18), and consecutive-column ratio limits (Corollary 2.19).
- [`ArcExpansion.lean`](Papers/arxiv_2404_18802/ArcExpansion.lean), [`ArcContraction.lean`](Papers/arxiv_2404_18802/ArcContraction.lean), [`Size3Enum.lean`](Papers/arxiv_2404_18802/Size3Enum.lean) (Section 2.5): arc expansion/contraction bijection (`expandMatching`, `expandMatching_surj`), closed-form enumeration of `c_{n,k} = a_{n,k}(321) = a_{n,k}(123)` (Theorem 2.20), and Table 2 verification (`table2_values`).
- [`Size3ClusterThickening.lean`](Papers/arxiv_2404_18802/Size3ClusterThickening.lean), [`Size3ClusterContract.lean`](Papers/arxiv_2404_18802/Size3ClusterContract.lean), [`Size3ClusterBijection.lean`](Papers/arxiv_2404_18802/Size3ClusterBijection.lean), [`Size3ClusterEnum.lean`](Papers/arxiv_2404_18802/Size3ClusterEnum.lean) (Section 2.5): 6-vertex block-disjointness of `pattern132`, cluster thickening/contraction bijection (`thicken_contractMatching132_eq`), binomial moments (`pattern132_cluster_binomial_sum`), alternating inclusion-exclusion sum for `d_{n,k}`, bivariate GF `D(z, u) = F(z + (u - 1) z^3)` (Theorem 2.21), and Table 3 verification (`table3_values`).
- [`Size3Asymptotics.lean`](Papers/arxiv_2404_18802/Size3Asymptotics.lean) (Section 2.5): asymptotics for `c_{n,k}` and `d_{n,k}`, and asymptotic avoidance (`c_{n,0} / (2n - 1)‼ → 1`, `d_{n,0} / (2n - 1)‼ → 1`).
- [`RNAStructure.lean`](Papers/arxiv_2404_18802/RNAStructure.lean) (Sections 1.1 & 3): `WatermanPontyStructure`, `Equiv.Perm.IsNoncrossingMatching`, `TauCeti.PlanarMatching`, `fullWatermanPontyEquiv`, crossing-pattern avoidance (`isNoncrossingMatching_occurrenceCount_eq_zero_of_asc`), per-bracket-kind stack conversion (`dotBracketPairList`, `dotBracketToEvenMatching`, `isNoncrossingMatching_dotBracketToEvenMatching`), and verified examples (Figures 1, 13, and 14, and PDB entries `4M4O`, `5U3G`, `7K16`).
- [`RNAShape.lean`](Papers/arxiv_2404_18802/RNAShape.lean) (Section 3 & Table 4): Rødland collapsed structure (`rnaShape`, `rnaShapeSize`), universal `pattern21` avoidance (`rnaShape_avoids_pattern21`), non-crossing preservation (`isNoncrossingMatching_rnaShape`), Motzkin enumeration (`card_isNonCrossing_avoid_pattern21`), containment avoidance of `132`/`321`/`213`, survival witnesses for `123`/`231`/`312`, and verified RNA shape profiles (`..(((.((..(((....))).(((.....))))))))..` → `(()())`, `4M4O`, `5U3G`, `7K16`).
