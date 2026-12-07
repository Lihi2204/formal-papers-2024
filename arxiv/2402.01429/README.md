# Prefixes of Stanley's Catalan Paths with Odd Returns to the $x$-Axis

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Helmut Prodinger, *"Prefixes of Stanley's Catalan paths with odd returns to the $x$-axis -- standard version and skew Catalan-Stanley paths"* (`arXiv:2402.01429v1`).

All definitions, lemmas, and theorems in this formalization are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s. All formalizable definitions, recurrences, generating-function identities, coefficient formulas, and numerical values in `main.tex` (`arXiv:2402.01429v1`) are covered, with statement discrepancies repaired and witnessed by explicit counterexamples in `## Formalization Notes`.

## Formalization Notes

All line references below refer to the compiled LaTeX source `main.tex` of `arXiv:2402.01429v1` (before `\end{document}` on line 845). Every mathematical discrepancy below is refuted on the paper's canonical objects in [ErrataWitnesses.lean](Papers/arxiv_2402_01429/ErrataWitnesses.lean) and proved in amended form in [StandardSection.lean](Papers/arxiv_2402_01429/StandardSection.lean) and [SkewExpansion.lean](Papers/arxiv_2402_01429/SkewExpansion.lean).

### 1. Missing Factor of `z` in Standard `F(u)` and `f_j` (Section 2, lines 377, 390, 400–402)

- **Printed statements (`arXiv:2402.01429v1`, lines 377, 390, 400–402)**:
  - Line 377 (rightmost expression) simplifies $F(u)$ from $\dfrac{z(\frac{r_2}{z}-1)(1+zu(\frac{r_2}{z}-1))}{1-(\frac{r_2}{z}-1)u^2}$ to $\dfrac{(1+uzr_2^2)r_2^2}{1-r_2^2 u^2}$, omitting the prefactor $z$ (note $\frac{r_2}{z} - 1 = r_2^2$, so $z(\frac{r_2}{z} - 1) = z r_2^2$).
  - Propagating this omitted factor of $z$, line 390 prints $F(u) = \sum_{k \ge 0} r_2^{2k+2} u^{2k} + z \sum_{k \ge 0} r_2^{2k+4} u^{2k+1}$, and lines 400–402 print $f_j = r_2^{j+1}$ for odd $j$ and $f_j = z r_2^{j+2}$ for even $j$.
- **Counterexamples (`ErrataWitnesses.lean`)**:
  - `Combinatorics.erratum_stdF_rational_printed` refutes $(1 - r_2^2 u^2) F(u) = r_2^2 (1 + u z r_2^2)$ at $[u^0 z^2]$ ($0 \ne 1$).
  - `Combinatorics.erratum_stdF_expansion_printed` refutes the line 390 expansion at $[u^0 z^2]$ ($0 \ne 1$).
  - `Combinatorics.erratum_stdFSeq_one_printed` and `Combinatorics.erratum_stdFSeq_two_printed` refute $f_1 = r_2^2$ (at $[z^2]$, $0 \ne 1$) and $f_2 = z r_2^4$ (at $[z^5]$, $0 \ne 1$).
- **Amended formalizations (`StandardSection.lean`)**:
  - `Combinatorics.stdF_rational`: $(1 - r_2^2 u^2) F(u) = z r_2^2 (1 + u z r_2^2)$.
  - `Combinatorics.stdF_expansion`: $F(u) = z \sum_{k \ge 0} r_2^{2k+2} u^{2k} + z^2 \sum_{k \ge 0} r_2^{2k+4} u^{2k+1}$.
  - `Combinatorics.stdFSeq_eq`: for $j \ge 1$, $f_j = z r_2^{j+1}$ when $j$ is odd and $f_j = z^2 r_2^{j+2}$ when $j$ is even. (Line 418 for $F(1) + G(1) + H(1)$ already incorporates the factor of $z$.)

### 2. Expansion-Ready Rational Forms of Skew `E(u), F(u), H(u), K(u)` (Section 3, lines 760, 762, 766, 768)

- **Printed statements (`arXiv:2402.01429v1`, lines 760, 762, 766, 768)**:
  Starting from the exact equations on lines 746–756, multiplying numerator and denominator by $(r_2 / z)^2 = r_2^2 / z^2$ turns the denominator factor $1 + 2 z^4 - r_2 z - z^3 r_2 - z^2 u^2$ into $(2 - z^2)^2 \bigl(1 - \bigl(\frac{r_2}{2 - z^2}\bigr)^2 u^2\bigr)$. In lines 760, 762, 766, and 768, the factor $r_2^2$ is omitted from the numerators (only $z^{-2}$ is shown), and the denominator factor is printed as $1 - \frac{z^2 r_2 u^2}{(2 - z^2)^2}$ rather than $1 - \bigl(\frac{r_2}{2 - z^2}\bigr)^2 u^2$.
- **Counterexamples (`ErrataWitnesses.lean`)**:
  - `Combinatorics.erratum_skewE_expansion_printed` (at $[u^0 z^5]$: $0 \ne 2$), `Combinatorics.erratum_skewF_expansion_printed` (at $[u^0 z^3]$: $0 \ne 1$), `Combinatorics.erratum_skewH_expansion_printed` (at $[u^0 z^1]$: $0 \ne 1$), and `Combinatorics.erratum_skewK_expansion_printed` (at $[u^0 z^4]$: $0 \ne 2$) refute the four printed equations.
  - `Combinatorics.erratum_skewE_expansion_denom_printed` shows that even after restoring $r_2^2$ in the numerator of $E(u)$, retaining $1 - \frac{z^2 r_2 u^2}{(2 - z^2)^2}$ in the denominator fails in the $u^2$ coefficient.
- **Amended formalizations (`SkewExpansion.lean`)**:
  - `Combinatorics.skewE_rational_expansion_mul`, `Combinatorics.skewF_rational_expansion_mul` (and `Combinatorics.skewF_rational_expansion_scaled_mul`), `Combinatorics.skewH_rational_expansion_mul` (and `Combinatorics.skewH_rational_expansion_scaled_mul`), and `Combinatorics.skewK_rational_expansion_mul`, together with the resulting expansions `Combinatorics.skewE_expansion`–`Combinatorics.skewK_expansion`.

### 3. Coefficient Extraction for `r_2^ℓ` vs `(r_2 / z)^ℓ` (Section 3, lines 793–798)

- **Printed statements (`arXiv:2402.01429v1`, lines 793–798)**:
  Line 793 sets $Z = z^2$ and writes $[Z^n] r_2^\ell = \frac{1}{2\pi i} \oint \frac{dZ}{Z^{n+1}} (2 + v)^\ell$, evaluating to the weighted trinomial sum on line 798 (with $N - 1$ for $n - 1$ on line 796). Since $2 + v = r_2 / z$, the contour integral computes $[Z^n] (r_2 / z)^\ell = [z^{2n + \ell}] r_2^\ell$ rather than $[Z^n] r_2^\ell$ (for odd $\ell$, $r_2^\ell$ is an odd series in $z$, not a series in $Z = z^2$).
- **Counterexamples (`ErrataWitnesses.lean`)**:
  - `Combinatorics.erratum_skewR2_pow_coeff_printed_one` ($\ell = 1, n = 1$): $[z^2] r_2 = 0 \ne 1$.
  - `Combinatorics.erratum_skewR2_pow_coeff_printed_two` ($\ell = 2, n = 2$, where $r_2^2 \in \mathbb{Q}\llbracket Z \rrbracket$): $[Z^2] r_2^2 = [z^4] r_2^2 = 4 \ne 13 = [Z^2] (r_2/z)^2$.
- **Amended formalizations (`SkewExpansion.lean`)**:
  - `Combinatorics.coeff_skewS_pow` (for $[Z^n] (r_2/z)^\ell = [Z^n] s(Z)^\ell$, $n \ge 1$) and `Combinatorics.coeff_add_skewR2_pow` (for $[z^{2n+\ell}] r_2(z)^\ell$, $n \ge 1$), plus `Combinatorics.coeff_add_skewR2_pow_alt`.

### 4. Non-Completable Partial Paths in the Skew 5-Layer Graph (Section 1, lines 188–190; Section 3, lines 427–428, 645, 782)

- **Observation (`arXiv:2402.01429v1`, lines 188–190, 427–428, 645, 782)**:
  Section 1 describes partial Stanley--Dyck paths equivalently as prefixes that can be completed to allowed paths and as paths in which no maximal down-run to the $x$-axis of even length has occurred. For standard Dyck paths this equivalence holds (`Combinatorics.isStanleyDyckPrefix_iff_exists_prefix_isStanleyDyckWord` in [StandardPaths.lean](Papers/arxiv_2402_01429/StandardPaths.lean)). For skew Stanley--Dyck paths, the 5-layer graph (Figure 4) and generating series $E(1) + F(1) + G(1) + H(1) + K(1)$ enumerate all `IsSkewStanleyPrefix` words (those without an even return to the $x$-axis, giving `38` words of length `7` on line 782). However, states in `IsSkewEState 1` (`e_1`, ending at height `1` with a red down-step `.R` after an even trailing down-run) cannot be extended to any `IsSkewStanleyWord`: an `.U` step is forbidden by the non-overlap rule after `.R`, and a down-step `.D` or `.R` produces an even-length return to the $x$-axis.
- **Witness (`ErrataWitnesses.lean`, [SkewPaths.lean](Papers/arxiv_2402_01429/SkewPaths.lean))**:
  - `Combinatorics.erratum_skewPrefix_not_completable` (combining `skewStanleyPrefixCount_values`, `skewECount_one_seven`, `isSkewEState_one_witness₁`/`₂`, and `not_completable_witness₁`/`₂`) establishes that `[.U, .U, .U, .U, .D, .D, .R]` and `[.U, .U, .U, .U, .D, .R, .R]` are counted among the `38` length-`7` words of `IsSkewStanleyPrefix`, yet neither admits any completion to an `IsSkewStanleyWord`. Equivalently, `Combinatorics.isCompletable_skewStanleyPrefix_iff` proves that an `IsSkewStanleyPrefix` word is completable to an `IsSkewStanleyWord` if and only if it is not in `IsSkewEState 1`.

### 5. Minor Typographical Notes (Informational Only)

- Line 705 prints `{f_0}` instead of `{f_1}` in the numerator coefficient of $u$ for $G(u)$ (formalized correctly in `Combinatorics.skewG_kernel_divided` in [SkewSection.lean](Papers/arxiv_2402_01429/SkewSection.lean)).
- Line 749 prints `{\it rw}` instead of `r_2` in the numerator of $F(u)$ (formalized correctly in `Combinatorics.skewF_rational_alt` in [SkewSection.lean](Papers/arxiv_2402_01429/SkewSection.lean)).
- Line 796 prints `N - 1` instead of `n - 1` as the exponent of $(1 + 3v + v^2)$ (repaired to `n - 1` in line 797 of the source).

## Source & Attribution

- **Title**: Prefixes of Stanley's Catalan paths with odd returns to the $x$-axis -- standard version and skew Catalan-Stanley paths
- **Author**: Helmut Prodinger
- **Copyright**: Copyright © 2024 Helmut Prodinger (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [https://arxiv.org/abs/2402.01429](https://arxiv.org/abs/2402.01429) (`arXiv:2402.01429v1`, 2024-02-02)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind, per Section 5 of CC BY 4.0.
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are an AI-generated formalization adapted from the source preprint `arXiv:2402.01429v1`, with repaired statements for the discrepancies cataloged in `## Formalization Notes`.
- **Non-Endorsement Notice**: No endorsement by the original author is implied.

## Module Structure

| Module | Paper Coverage (`arXiv:2402.01429v1`) | Key Formalized Results |
|:--- |:--- |:--- |
| [KernelMethod.lean](Papers/arxiv_2402_01429/KernelMethod.lean) | Algebraic kernel-method framework (Sections 1–3) | `PowerSeries.evalZeroConst`, `PowerSeries.divLinearZeroConst`, `PowerSeries.divX`, `PowerSeries.IsTriangular`, `PowerSeries.evalTri`, `PowerSeries.evenPartU`, `PowerSeries.oddPartU`, `PowerSeries.geomSeriesU`, `PowerSeries.evenGeomSeriesU` |
| [StandardPaths.lean](Papers/arxiv_2402_01429/StandardPaths.lean) | Section 1 (Figure 1, partial paths) & Section 2 (Figure 2 automaton, recurrences) | `IsDyckPrefix`, `IsStanleyOddReturns`, `IsStanleyDyckWord`, `IsStanleyDyckPrefix`, `isStanleyDyckPrefix_iff_exists_prefix_isStanleyDyckWord`, `card_stanleyDyckWord_length_8_eq_5`, `stdFCount_succ`, `stdHCount_succ`, `stdGCount_zero`, `stdGCount_one_succ`, `stdGCount_succ_succ` |
| [StandardSection.lean](Papers/arxiv_2402_01429/StandardSection.lean) | Section 2 (generating functions, kernel method, Exercise 26, ballot formula, total prefix GF) | `stdKernel_mul_stdG`, `stdG_kernel_divided`, `stdF_xi_eq`, `stdF_kernel_divided`, `stdFSeq_one_eq`, `stdHSeq_zero_eq`, `card_stanleyDyckWord_length_succ_succ`, `stdF_rational` (repaired), `stdH_rational`, `stdG_rational`, `stdF_expansion` (repaired), `stdG_expansion`, `stdH_expansion`, `coeff_add_stdR2_pow`, `stdFSeq_eq` (repaired), `stdGSeq_eq`, `stdHSeq_eq`, `stdPrefixGF_eq`, `stdPrefixCount_values` |
| [SkewPaths.lean](Papers/arxiv_2402_01429/SkewPaths.lean) | Section 3 (skew Dyck steps, Figure 3 automaton, Figure 4 5-layer graph, dead-end `e_1`) | `SkewDyckStep`, `NoSkewOverlap`, `IsSkewDyckPrefix`, `IsSkewDyckWord`, `skewDyckRun`, `IsSkewEState`–`IsSkewKState`, `skewStanleyPrefixCount_eq_sum`, `skewStanleyWordCount_eq_succ`, `skewECount_succ`–`skewKCount_succ`, `isCompletable_skewStanleyPrefix_iff`, `skewECount_one_seven`, `skewESet_one_seven` |
| [SkewSection.lean](Papers/arxiv_2402_01429/SkewSection.lean) | Section 3 (5-equation system, kernel root `r_2`, boundary solutions, rational forms) | `skewE_functional_eq`–`skewK_functional_eq`, `skewV`, `skewS`, `skewR2`, `two_mul_X_mul_skewR2`, `skewKernel_factor`, `skewG_kernel_divided`, `skewE_kernel_divided`–`skewK_kernel_divided`, `skewESeq_one_mul_eq`–`skewKSeq_zero_mul_eq`, `skewE_rational_alt`–`skewK_rational_alt` |
| [SkewExpansion.lean](Papers/arxiv_2402_01429/SkewExpansion.lean) | Section 1 (OEIS A002212) & Section 3 (expansion forms, `g_k`, total prefix GF, weighted trinomials) | `skewE_rational_expansion_mul`–`skewK_rational_expansion_mul` (repaired), `skewE_expansion`–`skewK_expansion` (repaired), `skewG_expansion`, `skewGSeq_eq`, `skewPrefixGF_eq`, `skewStanleyPrefixCount_values`, `weightedTrinomial`, `coeff_skewS_pow`, `coeff_add_skewR2_pow` (repaired), `coeff_skewV_values`, `coeff_skewR2_odd_values` |
| [ErrataWitnesses.lean](Papers/arxiv_2402_01429/ErrataWitnesses.lean) | Counterexamples to compiled `main.tex` discrepancies | `erratum_stdF_rational_printed`, `erratum_stdF_expansion_printed`, `erratum_stdFSeq_one_printed`, `erratum_stdFSeq_two_printed`, `erratum_skewE_expansion_printed`–`erratum_skewK_expansion_printed`, `erratum_skewE_expansion_denom_printed`, `erratum_skewR2_pow_coeff_printed_one`, `erratum_skewR2_pow_coeff_printed_two`, `erratum_skewPrefix_not_completable` |
