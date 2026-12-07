# A Generalization of Varnavides's Theorem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Asaf Shapira,
*"A Generalization of Varnavides's Theorem"*, `arXiv:2405.09402` (2024-05-15).

## Source & Attribution

- **Title**: *A Generalization of Varnavides's Theorem*
- **Author(s)**: Asaf Shapira
- **Copyright**: Copyright © 2024 Asaf Shapira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.09402 (`arXiv:2405.09402v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, structural equivalences, benchmark examples, intermediate
lemmas, and main results in the compiled preprint `arXiv:2405.09402` (Sections 1 and 2). Every
declaration is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no external axiom extensions (`megatheorem`s) and no open-conjecture hypotheses
on any theorem.

Let $E : \sum_{i=1}^k a_i x_i = 0$ be a homogeneous translation-invariant linear equation in $k$
variables with nonzero integer coefficients summing to zero (`IsInvariantEq`). For $\varepsilon > 0$,
the Turán threshold $R_E(\varepsilon)$ (`turanThreshold`) is the smallest integer $R \ge 1$ (valued
in $\mathbb{R}_{\ge 0 \infty}$, with $\top$ when no finite threshold exists) such that for every
$n \ge R$, every subset $S \subseteq \{1, \dots, n\}$ of size $\lvert S \rvert \ge \varepsilon n$
contains a solution to $E$ in pairwise distinct integers (`HasDistinctSolution`). The asymptotic
supersaturation constant $R^*_E(\varepsilon)$ (`supersatConst`) is the largest constant $r \in \mathbb{R}$
such that every $S \subseteq \{1, \dots, n\}$ of size $\lvert S \rvert \ge \varepsilon n$ contains at
least $(r - o_n(1)) n^{k-1}$ solutions to $E$ (`solutionCount`, which is asymptotically equivalent to
counting distinct solutions `distinctSolutionCount` whenever $k \ge 3$).

Key formalized results:

1. **Foundational equivalences and benchmarks (`Defs.lean`, `Benchmarks.lean`)**:
   - Equivalence between polynomial Turán bounds $R_E(\varepsilon) \le \varepsilon^{-C}$ (`IsSparse`)
     and power-saving subset bounds $\lvert S \rvert \ge n^{1-c}$ (`IsSparsePowerSaving`,
     `isSparse_iff_isSparsePowerSaving`), as well as between asymptotic abundance
     $R^*_E(\varepsilon) \ge \varepsilon^C$ (`IsAbundant`) and uniform finitary abundance
     (`IsAbundantUniform`, `isAbundant_iff_isAbundantUniform`) via interval-blowup amplification
     (`finitary_solutionCount_ge_supersatConst`).
   - Proof that every abundant invariant equation in $k \ge 3$ variables is sparse
     (`IsAbundant.isSparse`).
   - Concrete benchmarks: Sidon's equation $x_0 + x_1 - x_2 - x_3 = 0$ (`sidonEq`) satisfies
     $R_E(\varepsilon) \le \varepsilon^{-3}$ for $0 < \varepsilon < 1 / 5$ and is sparse
     (`turanThreshold_sidonEq_le`, `isSparse_sidonEq`); the three-term arithmetic progression
     equation $x_0 + x_1 - 2 x_2 = 0$ (`threeAPEq`) satisfies Behrend's lower bound
     $R_E(\varepsilon) \ge (1 / \varepsilon)^{c \log_2(1 / \varepsilon)}$
     (`behrend_turanThreshold_threeAPEq_ge`) and is not sparse (`not_isSparse_threeAPEq`).
2. **Varnavides's theorem for three-variable invariant equations (`Varnavides.lean`)**:
   - Finiteness of $R_E(\varepsilon)$ for all $\varepsilon > 0$ and all three-variable invariant
     equations via Bertrand prime lifting and the corners theorem over $\mathbb{F}_p$
     (`turanThreshold_ne_top_three`).
   - Quantitative Varnavides lower bound
     $R^*_E(\varepsilon) \ge 1 / (2 R_E(\varepsilon / (4 A))^2)$ (`varnavides_supersatConst_ge_three`)
     combined with a three-fold carry-free base-$A m$ avoiding-set product lower bound to establish
     Problem 1.2 ($R^*_E(\varepsilon) \ge 1 / R_E(\varepsilon^c)$ for small $\varepsilon > 0$,
     `SatisfiesGeneralizedVarnavides`) for every three-variable invariant equation
     (`satisfiesGeneralizedVarnavides_three`).
3. **Sparsity implies abundance in four variables (`AffineSampling.lean`, `FourVariables.lean`)**:
   - Complete formalization of Theorem 1.1: if a four-variable invariant equation $E$ satisfies
     $R_E(\varepsilon) \le \varepsilon^{-C}$ for all sufficiently small $\varepsilon > 0$, then
     $R^*_E(\varepsilon) \ge \frac{1}{2} \varepsilon^{8 C}$ for all sufficiently small
     $\varepsilon > 0$ (`supersatConst_ge_half_mul_rpow_eight`), proved for all integers $n$ via
     Bertrand prime reduction to $\mathbb{F}_p$, pairwise-independent $d$-dimensional random affine
     sampling, Behrend sphere slices with no three collinear points, carry-free base-$A t$ digit
     encoding, and $\mathbb{F}_p$ Cramer fiber bounds.
   - Equivalence of sparsity and abundance for all four-variable invariant equations
     (`isSparse_iff_isAbundant_four`) and concrete specialization to Sidon's equation
     (`supersatConst_sidonEq_ge`, `isAbundant_sidonEq`, `satisfiesGeneralizedVarnavides_sidonEq`).

## Section-to-Module Mapping

| Paper Section & Items (`arXiv:2405.09402`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Abstract & Section 1: Invariant equations, $R_E(\varepsilon)$, $R^*_E(\varepsilon)$, Footnote 1 sparsity equivalence, uniform abundance, `abundant → sparse`, and Problem 1.2 | `Papers/arxiv_2405_09402/Defs.lean` | `IsInvariantEq`, `HasDistinctSolution`, `solutionCount`, `distinctSolutionCount`, `turanThreshold`, `supersatConst`, `isGreatest_supersatConst`, `IsSparse`, `IsSparsePowerSaving`, `isSparse_iff_isSparsePowerSaving`, `IsAbundant`, `IsAbundantUniform`, `isAbundant_iff_isAbundantUniform`, `IsAbundant.isSparse`, `SatisfiesGeneralizedVarnavides`, `GeneralizedVarnavidesProblem` |
| Section 1: Sidon sparsity benchmark and Behrend Footnote 2 non-sparsity benchmark for $a + b = 2 c$ | `Papers/arxiv_2405_09402/Benchmarks.lean` | `sidonEq`, `isInvariantEq_sidonEq`, `turanThreshold_sidonEq_le`, `isSparse_sidonEq`, `threeAPEq`, `isInvariantEq_threeAPEq`, `behrend_turanThreshold_threeAPEq_ge`, `not_isSparse_threeAPEq` |
| Section 2.1 & Section 2.2 shared machinery: Bertrand prime reduction, $\mathbb{F}_p$ affine Chebyshev concentration, sphere slices without 3 collinear points, Cramer fibers, and base-$B$ encoding | `Papers/arxiv_2405_09402/AffineSampling.lean` | `exists_bertrand_prime_mul`, `card_zmod_solutions_eq_int_solutions`, `evalAffine`, `card_goodAffineFinset_ge_half`, `sphereSlice`, `exists_large_sphereSlice`, `affineIndependent_real_of_sphereSlice`, `card_affine_fiber_three_eq`, `card_affine_fiber_one_le_one`, `baseEncode`, `sum_mul_baseEncode_eq_zero_iff` |
| Section 1 (Problem 1.2 for $k = 3$) & Section 2.1: Proof of Varnavides's theorem for 3-variable invariant equations | `Papers/arxiv_2405_09402/Varnavides.lean` | `IsSparse.isAbundant_of_satisfiesGeneralizedVarnavides`, `turanThreshold_ne_top_three`, `varnavides_supersatConst_ge_three`, `satisfiesGeneralizedVarnavides_three`, `turanThreshold_threeAPEq_ne_top`, `satisfiesGeneralizedVarnavides_threeAPEq` |
| Section 1 (Theorem 1.1) & Section 2.2: Proof that every sparse 4-variable invariant equation is abundant, plus Sidon specializations | `Papers/arxiv_2405_09402/FourVariables.lean` | `IsHelpfulTuple`, `helpfulTupleFinset`, `exists_box_params_three_halves`, `exists_box_params_two_mul`, `supersatConst_ge_half_mul_rpow_eight`, `isAbundant_of_isSparse_four`, `isSparse_iff_isAbundant_four`, `IsAbundant.satisfiesGeneralizedVarnavides`, `satisfiesGeneralizedVarnavides_of_isSparse_four`, `supersatConst_sidonEq_ge`, `isAbundant_sidonEq`, `satisfiesGeneralizedVarnavides_sidonEq` |
| Paper Umbrella Re-export | `Papers/arxiv_2405_09402.lean` | Re-exports `Defs`, `Benchmarks`, `AffineSampling`, `Varnavides`, and `FourVariables` |
