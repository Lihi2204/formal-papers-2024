# Formalization of `arXiv:2412.19503v4`: *A polynomial bosonic form of statistical configuration sums and the odd/even minimal excludant in integer partitions*

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A polynomial bosonic form of statistical configuration sums and the odd/even minimal excludant in integer partitions*
- **Author(s)**: Taichiro Takagi
- **Copyright**: Copyright © 2026 Taichiro Takagi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.19503 (`arXiv:2412.19503v4`, `takagi2025.tex`); DOI: https://doi.org/10.1007/s00026-025-00792-9; Annals of Combinatorics, Published online: 06 February 2026, 31 pages
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **Sections 1–8 and Appendices A–C** of `arXiv:2412.19503v4` (`takagi2025.tex`), including all numbered theorems, propositions, corollaries, lemmas, remarks, worked examples (Examples 1–8), and Tables 1–2 at `n = 8`. All declarations live inside `namespace Papers.arxiv_2412_19503` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

Four minor domain/boundary discrepancies found in statements of the source manuscript (Proposition 9, Proposition 12, Appendix B's $n = 0$ odd-spinon term, and Appendix C's half-domain condition) are documented with compiling genuine-carrier counterexamples and verified sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2412_19503.lean`](Papers/arxiv_2412_19503/): Root export module re-exporting all 16 submodules.
- [`ModularMex.lean`](Papers/arxiv_2412_19503/ModularMex.lean): Modular minimal excludants `mexMod`, `mexOdd`, `mexEven`, counts $p^{(r)}_{2,1}(n)$, $p^{(r)}_{2,2}(n)$, $p_{2,1}(n)$, $p_{2,2}(n)$, integer-indexed Gaussian polynomials `intQBinom`, bosonic forms `bosonicZ`, and Andrews–Newman polynomials `andrewsNewmanB`.
- [`MexQSeries.lean`](Papers/arxiv_2412_19503/MexQSeries.lean): Section 3 formal Cauchy/Euler–Durfee identity, generating series for $p^{(r)}_{2,1}(n)$, $p^{(r)}_{2,2}(n)$, and $p_{2,2}(n)$, conjugate Bailey pairs, and complex analytic evaluations.
- [`BosonicRecursion.lean`](Papers/arxiv_2412_19503/BosonicRecursion.lean): Section 4.1 bosonic recursions (`bosonicX`, `bosonicXPlus`) and Gaussian-polynomial difference identities.
- [`BitSequenceCrystal.lean`](Papers/arxiv_2412_19503/BitSequenceCrystal.lean): Section 4.2 bit-sequence energy, path encodings, `epsilonOne`, `BitSeqEps`, crystal bridge, `bitZEps`, Example 4, Example 5, and `prop10_counterexamples`.
- [`FrobeniusBitBijection.lean`](Papers/arxiv_2412_19503/FrobeniusBitBijection.lean): Section 5 Frobenius bijection `frobeniusEquiv`, `frobeniusEps1`, Example 6 / Fig. 1, and Andrews–Newman `B_n(q)` combinatorial proof and nonnegativity.
- [`RimHookStrip.lean`](Papers/arxiv_2412_19503/RimHookStrip.lean): Sections 2 & 6 rim-hook operations, Section 2 iterative stripping loop `stripRightmostLoop`, `AtMostParts`, `PartsLe`, `PartsInIoc`, and rim-hook sticking `stickRimHookStep`.
- [`RimHookBijection.lean`](Papers/arxiv_2412_19503/RimHookBijection.lean): Section 6 bijections $\Psi^{(a)}$, $\Xi^{(a)}$ (`psiEquiv`), `prop12_literal_sdiff_counterexample`, Example 7, Corollary 13 ($\Phi^{(a)}$), and agreement of `stripPsi₁` with `stripRightmostLoop`.
- [`DurfeeDecomposition.lean`](Papers/arxiv_2412_19503/DurfeeDecomposition.lean): Sections 2 & 7 generalized Durfee rectangle decomposition `durfeeRectDecompEquiv`, `residualDiag`, `rankStat`, `sqrank`, and `rerank`.
- [`SqrankRerank.lean`](Papers/arxiv_2412_19503/SqrankRerank.lean): Sections 2, 7, and 8 slice generating series, **Theorem 1** (`countSqrank_eq_countMexOdd`, `countRerank_eq_countMexEven`), **Corollary 2** (`card_even_rerank_eq_countMexEvenModFour`), and Section 8 identity $p_{2,1}(n) = p_e(n)$ (`card_even_sqrank_eq_card_even_parts`).
- [`SqrankExamples.lean`](Papers/arxiv_2412_19503/SqrankExamples.lean): Worked verifications of Examples 1, 2, and 8 ($\lambda = (19, 16, 9, 2, 1)$), Example 3, and Tables 1–2 for all 22 partitions of $n = 8$.
- [`KostkaHookFormula.lean`](Papers/arxiv_2412_19503/KostkaHookFormula.lean): Appendix A Macdonald hook-length derivation for $K_{(2^s 1^{L-2s}), (1^L)}(q)$.
- [`TableauCharge.lean`](Papers/arxiv_2412_19503/TableauCharge.lean): Appendix A standard Young tableau bijection, Nakayashiki–Yamada index/charge formula, and box-ball system involution `bbsSigma`.
- [`LevelRestrictedKostka.lean`](Papers/arxiv_2412_19503/LevelRestrictedKostka.lean): Appendix B path-maximum slices, level-restricted Kostka polynomials, singleton evaluations, spinon identities, and `spinon_odd_zero_counterexample`.
- [`WarnaarBranching.lean`](Papers/arxiv_2412_19503/WarnaarBranching.lean): Appendix B Warnaar level-1 string functions, $\mathfrak{sl}_2$ characters, branching functions, and null-root degree-$n$ multiplicity identifications.
- [`AffineCharacters.lean`](Papers/arxiv_2412_19503/AffineCharacters.lean): Appendix B complex analytic (`‖q‖ < 1`) spinon and affine $\widehat{\mathfrak{sl}}_2$ character specializations.
- [`AbfConfigSum.lean`](Papers/arxiv_2412_19503/AbfConfigSum.lean): Appendix C Andrews–Baxter–Forrester regime-II configuration sums, `abfZ_domain_counterexamples`, and local-extrema path identity.

## Formalization Notes

### Source Notes and Discrepancy Log (`arXiv:2412.19503v4`)

This section records boundary and domain-condition discrepancies identified while formalizing Taichiro Takagi, *A polynomial bosonic form of statistical configuration sums and the odd/even minimal excludant in integer partitions* (`arXiv:2412.19503v4`, `takagi2025.tex`), together with the corresponding Lean 4 counterexample witnesses and sharp repairs.

### 1. Section 4.2, Proposition 9 (Eq. (30))

- **Compiled source statement**: States
  $$Z^{(r)}_{L,s}(q) = {L \brack s - r} - {L \brack s - r - 1}$$
  without repeating the half-domain bound $2s \le L + r$ (or $2s \le L + 1$ when $r = 0$) inherited from Propositions 6 and 8.
- **Discrepancy**: Outside the half-domain ($2s > L + r$, other than $r = 0, L = 2s - 1$), $\mathcal{H}^{(r)}(L, s)$ is empty so $Z^{(r)}_{L,s}(q) = 0$, whereas the difference of Gaussian polynomials is generally nonzero:
  - At $(L, s, r) = (2, 2, 0)$: $Z^{(0)}_{2,2}(q) = 0$ while $\binom{2}{2}_q - \binom{2}{1}_q = -q \ne 0$.
  - At $(L, s, r) = (4, 3, 1)$: $Z^{(1)}_{4,3}(q) = 0$ while $\binom{4}{2}_q - \binom{4}{1}_q = q^2 + q^4 \ne 0$.
- **Counterexample & repair**:
  - Counterexample: `Papers.arxiv_2412_19503.prop10_counterexamples` (`BitSequenceCrystal.lean`).
  - Sharp repair: `Papers.arxiv_2412_19503.bitZEps_eq_sub_intQBinom` under $(r = 0 \land 2s \le L + 1) \lor 2s \le L + r$, and `Papers.arxiv_2412_19503.bitZEps_two_mul_add_a` for all $(L, s) = (2n + a, n)$ (`BitSequenceCrystal.lean`).

### 2. Section 6, Proposition 12

- **Compiled source statement**: States an energy-preserving bijection between $\mathscr{P}^{(n)}$ and $\mathscr{P}^{(n)}_{n+a} \times (\mathscr{P}_{2n+a} \setminus \mathscr{P}_{n+a})$, writing the second factor of the codomain of $\Psi^{(a)}$ and domain of $\Xi^{(a)}$ as $\mathscr{P}_{2n+a} \setminus \mathscr{P}_{n+a}$.
- **Discrepancy**: Taken as a literal set difference of $\mathscr{P}_{2n+a}$ and $\mathscr{P}_{n+a}$, $\mathscr{P}_{2n+a} \setminus \mathscr{P}_{n+a}$ excludes the empty partition (causing a mismatch at $(n, a) = (1, 0), M = 0$: cardinality $1$ vs. $0$) and includes partitions mixing parts strictly exceeding $n + a$ with parts at most $n + a$ (such as $\mu = (2, 1)$ at $(n, a) = (1, 0), M = 3$: cardinality $1$ vs. $2$).
- **Counterexample & repair**:
  - Counterexample: `Papers.arxiv_2412_19503.prop12_literal_sdiff_counterexample` (`RimHookBijection.lean`).
  - Repair: As confirmed by the paper's proof (each stripped rim hook has size in $(n + a, 2n + a]$), generating function $\prod_{j = n+a+1}^{2n+a} (1 - q^j)^{-1}$, and Corollary 13 part-splitting, the intended second factor is `PartsInIoc (n + a) (2 * n + a)` (partitions whose parts all lie in $(n + a, 2n + a]$), realized bijectively by `Papers.arxiv_2412_19503.psiEquiv` and `Papers.arxiv_2412_19503.psiCardEquiv` (`RimHookBijection.lean`).

### 3. Appendix B (Level-Restricted Kostka Spinon Identity for $p^{(r)}_{2,1}(n)$)

- **Compiled source statement**: Writes $\mathcal{H}^{(0)}(L, s) = \coprod_{l=1}^{L-s} \mathcal{H}^{(0, l)}(L, s)$ with $\mathcal{H}^{(0,1)}(2n, n) = \{01\cdots 01\}$ and inserts $K^{(1)}_{(2^n), (1^{2n})}(q)$ for all $n \ge 0$ in the odd-spinon generating function identity:
  $$\sum_{n \ge 0} p^{(r)}_{2,1}(n) q^n = \sum_{n \ge 0} \frac{K_{(2^{n-r} 1^{2r}), (1^{2n})}(q) K^{(1)}_{(2^n), (1^{2n})}(q)}{(q; q)_{2n}}.$$
- **Discrepancy**: At $n = 0$ ($L = s = 0$), $\mathcal{H}^{(0)}(0, 0)$ consists of the empty word $\emptyset$ whose path encoding has maximum $0$ over $0 \le i \le 0$ (and an empty index range $1 \le i \le 0$). Thus $\mathcal{H}^{(0,1)}(0, 0) = \emptyset$, giving $K^{(1)}_{\emptyset, \emptyset}(q) = 0$ whereas $K^{(0)}_{\emptyset, \emptyset}(q) = 1 = q^{0^2}$. Consequently, at $r = 0$, the literal $n = 0$ summand vanishes and the right-hand side has constant term $0 \ne 1 = p^{(0)}_{2,1}(0)$.
- **Counterexample & repair**:
  - Counterexamples: `Papers.arxiv_2412_19503.bitSeqZeroMax_zero_counterexample` and `Papers.arxiv_2412_19503.spinon_odd_zero_counterexample` (`LevelRestrictedKostka.lean`).
  - Repairs: For $r \ge 1$, the $n = 0$ Kostka prefactor vanishes anyway so the identity holds verbatim (`hasSum_spinon_countMexOdd_pos` in `LevelRestrictedKostka.lean`, `branchingLambda0Complex_eq_tsum_spinon_pos` in `AffineCharacters.lean`); for all $r \ge 0$, using level $0$ at $n = 0$ (and level $1$ for $n \ge 1$) yields the exact identity (`hasSum_spinon_countMexOdd`, `branchingLambda0Complex_eq_tsum_spinon`).

### 4. Appendix C (Andrews–Baxter–Forrester Regime-II Configuration Sums)

- **Compiled source statement**: States the recursion relations (`(2.6.2)`–`(2.6.3)` of Andrews–Baxter–Forrester) and closed forms
  $$Z_{L,s}^{\nearrow}(q) = q^{s/2} \left({L \brack s} - {L \brack s-1}\right), \qquad Z_{L,s}^{\searrow}(q) = q^{(L-s)/2} \left({L \brack s} - q {L \brack s-1}\right)$$
  without repeating the half-domain condition $2s \le L$ (inherited from $b = L + 1 - 2s \ge 1$).
- **Discrepancy**: For $2s > L$, $\mathcal{H}^{(0)}(L, s)$ is empty so $Z_{L,s}^{\nearrow}(q) = Z_{L,s}^{\searrow}(q) = 0$, whereas the right-hand side does not vanish in general:
  - For $Z_{L,s}^{\searrow}$ at $(L, s) = (1, 1)$: $Z_{1,1}^{\searrow}(q) = 0$ while $1 - q \ne 0$.
  - For $Z_{L,s}^{\nearrow}$ at $(L, s) = (2, 2)$: $Z_{2,2}^{\nearrow}(q) = 0$ while $q(1 - (1 + q)) = -q^2 \ne 0$.
- **Counterexample & repair**:
  - Counterexample: `Papers.arxiv_2412_19503.abfZ_domain_counterexamples` (`AbfConfigSum.lean`).
  - Sharp repairs: `Papers.arxiv_2412_19503.abfZUp_eq_sub_intQBinom` under $2s \le L + 1$, and `Papers.arxiv_2412_19503.abfZUp_rec`, `Papers.arxiv_2412_19503.abfZDown_rec`, and `Papers.arxiv_2412_19503.abfZDown_eq_sub_intQBinom` under $2s \le L$ (`AbfConfigSum.lean`).
