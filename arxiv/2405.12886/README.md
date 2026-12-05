# Formalization of `arXiv:2405.12886`

Lean 4 (`v4.36.0`) formalization of **The Recovery of $\lambda$ from a Hilbert Polynomial** by Joseph Donato and Monica Lewis (`arXiv:2405.12886v1`, 2024; later revisions of `arXiv:2405.12886` carry the title *Improved Asymptotic Runtime of Gotzmann's Decomposition* by Joseph Donato).

All theorems, algorithms, and complexity analyses in the compiled TeX source (`main.tex`) are formalized unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2405_12886`, exported via `Papers/arxiv_2405_12886.lean`.

## Source & Attribution

- **Title**: *The Recovery of $\lambda$ from a Hilbert Polynomial* (later revisions of `arXiv:2405.12886` are titled *Improved Asymptotic Runtime of Gotzmann's Decomposition*)
- **Author(s)**: Joseph Donato, Monica Lewis
- **Year / Version**: 2024 (`arXiv:2405.12886v1`; subsequent arXiv revisions dated up to 2026)
- **Copyright**: Copyright © 2024 Joseph Donato and Monica Lewis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.12886v1 (`arXiv:2405.12886v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

There are **0** `sorry`, **0** `admit`, **0** `native_decide`, **0** custom axioms, **0** `megatheorem` axioms, and **0** conjecture axioms.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2405_12886.lean` | Public umbrella re-exporting all submodules |
| `Papers/arxiv_2405_12886/Defs.lean` | `binomialPoly`, `IsGotzmannPartition`, `gotzmannPoly`, `gotzmannBlock`, `IsHomogeneousIdeal`, `hilbertFunction`, `HasHilbertPolynomial`, `IsIntValuedPoly` |
| `Papers/arxiv_2405_12886/DiscreteDerivatives.lean` | Theorems 2, 3, 4, 5 (Cahen–Chabert), Gotzmann leading-term formula, and uniqueness of Gotzmann's decomposition |
| `Papers/arxiv_2405_12886/MacaulayShadow.lean` | Monomial lex order, compression, and Macaulay's shadow theorem |
| `Papers/arxiv_2405_12886/GotzmannStabilization.lean` | Final lex-segment Gotzmann formula, strict lex monotonicity, and stabilization |
| `Papers/arxiv_2405_12886/MacaulayTheorem.lean` | Macaulay's Theorem 1, explicit monomial ideal `gotzmannIdeal`, and zero-ideal classification |
| `Papers/arxiv_2405_12886/NaiveAlgorithm.lean` | `nonIncrSeqs`, weak-composition bijection, Algorithm 1 (`naiveRecover`), `r_max` limitation, and Section 2 complexity bounds |
| `Papers/arxiv_2405_12886/DiscreteDerivativeAlgorithm.lean` | Algorithm 2 (`reduceSeq`), Theorem 6, Algorithm 3 (`discreteDerivativeRecover`), Section 4 complexity bounds, and non-degenerate witnesses |

## Paper-to-Lean Correspondence

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2405_12886.*`) |
| :--- | :--- |
| Theorem 1 (Macaulay, `main.tex:46-48`) | `macaulay_hilbertPolynomial_iff`, `macaulay_hilbertPolynomial_all_ideals_iff`, `zeroIdeal_hilbertPolynomial`, `zeroIdeal_hilbertPolynomial_not_gotzmannLe` |
| `nonIncrSeqs(m, n)` & weak compositions (`main.tex:57, 89`) | `nonIncrSeqs`, `mem_nonIncrSeqs_iff`, `nodup_nonIncrSeqs`, `nonIncrSeqsEquivWeakComp`, `length_nonIncrSeqs`, `length_nonIncrSeqs_le` |
| `generateDataPoints`, `compare` (`main.tex:58-59`) | `evalList`, `generateDataPoints`, `ratChoose`, `evalGotzmannAt`, `compare`, `compare_eq_true_iff` |
| Algorithm 1: Naive Recovery (`main.tex:63-86`) | `naiveCandidates`, `naiveRecover`, `naiveRecover_sound`, `naiveRecover_complete`, `naiveRecover_limitation` |
| Section 2 complexity bounds (`main.tex:87-91`) | `compareCost`, `naiveActualBinomCost`, `naiveWorstBinomCost`, `naiveLoopBinomCost_le`, `naiveLoopTotalCost_le`, `naiveWorstBinomCost_const` |
| Theorem 2(1) (`main.tex:103`) | `fwdDiff_eq_zero_iff_isConstSeq`, `fwdDiff_eq_fwdDiff_iff` |
| Theorem 2(2) (`main.tex:104`) | `comp_add_one_sub_degree_and_leadingCoeff`, `isPolySeq_fwdDiff` |
| Theorem 2(3) (`main.tex:105`) | `theorem2_part3_counterexample`, `exists_isPolySeq_fwdDiff_iter_eq_const` |
| Theorem 2(4) (`main.tex:106`) | `fwdDiff_iter_eq_zero_iff_isPolySeqDegreeLt` |
| Theorem 3 (`main.tex:137-139`) | `binomialPoly_int_valued`, `isIntValuedPoly_binomialPoly` |
| Theorem 4 (`main.tex:141-147`) | `binomialPoly_comp_add_one_sub`, `fwdDiff_binomialPoly`, `fwdDiff_binomialPoly_of_pos` |
| Exponential partition & leading $\Delta$ (`main.tex:151-156`) | `IsValidExpPartition`, `expandExpPartition`, `gotzmannPoly_leading_data`, `fwdDiff_iter_gotzmannPoly_leading`, `gotzmannPoly_injective` |
| Algorithm 2: `reduce(p, n)` (`main.tex:157-176`) | `notConstant`, `diffStep`, `reduceSeq`, `reduceSeq_evalList`, `reduceSeq_evalList_minimal` |
| Algorithm 3: Discrete Derivative Recovery (`main.tex:177-204`) | `subtractBlock`, `isIntegerSeq`, `isZeroSeq`, `discreteDerivativeLoop`, `discreteDerivativeRecover`, `discreteDerivativeRecover_eq_some_iff`, `discreteDerivativeRecover_iff_hilbertPolynomial` |
| Theorem 5 (Cahen–Chabert, `main.tex:206-209`) | `isIntValuedPoly_iff_consecutive_at`, `isIntValuedPoly_iff_consecutive` |
| Theorem 6 (`main.tex:211-216`) | `reduceSeq_rat_not_int` |
| Section 4 complexity & comparison (`main.tex:219-220`) | `reduceSeqSubOps`, `reduceSeqSubOps_evalList`, `reduceSeqSubOps_evalList_X`, `subtractBlockCost`, `discreteDerivativeReduceOps_le`, `discreteDerivativeBinomCost_eq_compareCost`, `discreteDerivativeBinomCost_le_naiveActualBinomCost`, `discreteDerivativeTotalCost_le` |
| Concrete non-degenerate witnesses | `witness_gotzmann_example_2_1`, `witness_gotzmann_example_3_2_2_1`, `witness_non_hilbert_negative`, `witness_non_int_poly` |

## Upstream Library Reuse

- **Mathlib**: `fwdDiff` (`Mathlib.Algebra.Group.ForwardDiff`), `descPochhammer` (`Mathlib.RingTheory.Polynomial.Pochhammer`), `Ring.choose` (`Mathlib.RingTheory.Binomial`), `MvPolynomial.homogeneousSubmodule` and `MvPolynomial.homogeneousComponent` (`Mathlib.RingTheory.MvPolynomial.Homogeneous`), `LinearIndependent.fintype_card_le_finrank` (`Mathlib.LinearAlgebra.Dimension.Finite`), and `Submodule.finrank_quotient_add_finrank` (`Mathlib.LinearAlgebra.Dimension.DivisionRing`).
- **TauCeti**: `TauCeti.Ring.choose_intCast` (`TauCeti.RingTheory.Binomial`), `TauCeti.finrank_homogeneousSubmodule_eq_multichoose` (`TauCeti.RingTheory.MvPolynomial.Finrank`), and `MvPolynomial.sum_homogeneousComponent_of_totalDegree_le` (`TauCeti.RingTheory.MvPolynomial.Homogeneous`).

## Formalization Notes

1. **Theorem 1 — zero ideal exclusion and homogeneity (`main.tex:46-48`, `arXiv:2405.12886v1`)**: As literally written, Theorem 1 quantifies over ideals in $R = \mathbb{C}[x_0, \dots, x_n]$ without stating homogeneity or $I \neq (0)$. For the zero ideal $I = (0)$, the Hilbert polynomial of $R/(0) = R$ is $\binom{x+n}{n} = h_{(n+1)}(x)$ of degree $n$, which cannot be written as $\sum_{i=1}^r \binom{x+\lambda_i-i}{\lambda_i-1}$ with $n \ge \lambda_1 \ge \dots \ge \lambda_r \ge 1$ (`Papers.arxiv_2405_12886.zeroIdeal_hilbertPolynomial` and `Papers.arxiv_2405_12886.zeroIdeal_hilbertPolynomial_not_gotzmannLe`). We prove Macaulay's theorem sharply for all nonzero homogeneous ideals (`Papers.arxiv_2405_12886.macaulay_hilbertPolynomial_iff`, allowing the empty partition $r = 0$ for $p = 0$) as well as the full classification including $I = (0)$ (`Papers.arxiv_2405_12886.macaulay_hilbertPolynomial_all_ideals_iff`).
2. **Theorem 2, part 3 — nonzero constant requirement (`main.tex:105`, `arXiv:2405.12886v1`)**: Part 3 states that for any constant sequence $c$ and any $n > 0$, there is a polynomial $g$ of degree $n$ with $\Delta^n g = c$. In characteristic zero, every polynomial $g$ of exact degree $n > 0$ satisfies $\Delta^n g = n! \cdot \mathrm{lc}(g) \neq 0$, so the claim fails when $c = 0$ (`Papers.arxiv_2405_12886.theorem2_part3_counterexample`). The sharp corrected statement requiring $c \neq 0$ is proved in `Papers.arxiv_2405_12886.exists_isPolySeq_fwdDiff_iter_eq_const`.
3. **Section 4 — individual vs. aggregated `reduce(p*, n)` cost (`main.tex:219`, `arXiv:2405.12886v1`)**: Line 219 notes an individual call `reduce(p*, n)` as $\mathcal{O}(\deg(p^*)^2)$, whereas Algorithm 3 (`main.tex:193`) passes the fixed initial vector length $n + 1 = \deg(p) + 1$. For a linear remainder $p^*(x) = x$ ($\deg(p^*) = 1$), a single call `reduceSeq (evalList X n)` performs exactly $n$ subtractions (`Papers.arxiv_2405_12886.reduceSeqSubOps_evalList_X`), scaling as $\Theta(\deg(p^*) \cdot n)$ rather than $\mathcal{O}(\deg(p^*)^2)$ individually. Nevertheless, summed over all at most $n + 1$ iterations of Algorithm 3, $\sum_{d=0}^n d \cdot n \le 2 \sum_{k=1}^{n+1} k^2$, so the paper's overall worst-case complexity bound holds verbatim (`Papers.arxiv_2405_12886.discreteDerivativeReduceOps_le`, `Papers.arxiv_2405_12886.discreteDerivativeTotalCost_le`).
