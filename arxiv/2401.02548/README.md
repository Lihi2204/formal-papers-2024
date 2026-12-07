# Formalization of *On the order of Erdős-Rogers functions* (`arXiv:2401.02548`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the order of Erdős-Rogers functions* by Dhruv Mubayi and Jacques
Verstraete (`arXiv:2401.02548v2`, submitted `2024-01-04`, revised `2024-02-08`, compiled source
`ErdosRogers-revised.tex`).

## Scope

Every definition, proposition, lemma, and theorem in the paper (Sections 1–5 and the Section 6
Appendix) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no additional axioms, megatheorems, or open-conjecture hypotheses.

## Formalization Notes

Source: Dhruv Mubayi and Jacques Verstraete, *On the order of Erdős-Rogers functions*,
`arXiv:2401.02548v2` (submitted `2024-01-04`, revised `2024-02-08`, `ErdosRogers-revised.tex`).

Every theorem, proposition, and lemma statement in `ErdosRogers-revised.tex` (`arXiv:2401.02548v2`)
holds as stated and is formalized without modification under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Below we record three minor intermediate proof-step formula
discrepancies in Sections 4.1 and 5, together with their compiling Lean 4 counterexamples on
classical Hermitian unital carriers and the repaired proof steps.

1. **Section 4.1, Proof of Lemma 2 (`ErdosRogers-revised.tex`, line 294)**:
   - **Compiled statement**: Line 294 bounds the number of $(s + 1)$-fans containing distinct lines
     $\ell$ and $\ell'$ by writing $4(2a\log q)^s \le (2a\log q)^s = k$ after counting ordered
     point tuples on lines of size at most $2a\log q$.
   - **Discrepancy and counterexample**: Under the hypotheses of Lemma 2 ($s \ge 3$, $a \ge 128$,
     and prime power $q \ge a\log q$), one has $(2a\log q)^s > 0$, so
     $4(2a\log q)^s > (2a\log q)^s$; see `Papers.arxiv_2401_02548.errata_lemma2_proof_factor_four_false`
     (`Papers/arxiv_2401_02548/PointSampling.lean`, instantiated on `Configuration.HermitianUnitalPoint τ`
     at $q = 2^{10}$).
   - **Formalization**: Applying the upper-tail Chernoff bound (Proposition 1) to secant lines with
     $\varepsilon = 1/2$ yields $|\ell \cap P| \le \frac{3}{2}a\log q$ for every line with failure
     probability $< 1/3$, and counting unordered subsets of sizes $s - 2$ and $s - 1$
     (`Papers.arxiv_2401_02548.card_fans_containing_pair_le`) bounds the number of $(s + 1)$-fans
     containing $\{\ell, \ell'\}$ by $2(\frac{3}{2}a\log q)^s \le (2a\log q)^s = k$ for all $s \ge 3$
     (`Papers.arxiv_2401_02548.exists_sampledPartialLinearSpace`).

2. **Section 5, Proof of Theorem 1 (`ErdosRogers-revised.tex`, lines 466 and 495–498)**:
   - **Compiled statement**: Line 466 selects Lovász local lemma parameter $\gamma = 1/(32 s b k)$.
     Using Eq. (10) (line 454), $\lambda \le \frac{1}{2} b k \sum_{p \in P_X} |X_p|$,
     lines 490–496 reduce $e \cdot \Pr(A_X) \le \exp(-\log(N + 1) - 2\gamma\lambda)$ to
     $\exp(-\frac{1}{32s}\sum_{p \in P_X} |X_p|) \le \exp(-32 b q^2 \log q + \frac{1}{64s}\sum_{p \in P_X} |X_p|)$
     (line 496) and then to $\exp(-\frac{1}{64s}\sum_{p \in P_X} |X_p|) \le \exp(-32 b q^2 \log q)$
     (line 498).
   - **Discrepancy and counterexample**: At $\gamma = 1/(32 s b k)$ and
     $\lambda = \frac{1}{2} b k \sum_{p \in P_X} |X_p|$, one has
     $2\gamma\lambda = \frac{1}{32s}\sum_{p \in P_X} |X_p|$ rather than
     $\frac{1}{64s}\sum_{p \in P_X} |X_p|$, so the sufficient condition
     $\exp(-\frac{1}{32s}\sum_{p \in P_X} |X_p|) \le \exp(-32 b q^2 \log q - 2\gamma\lambda)$
     simplifies to $0 \le -32 b q^2 \log q$ and fails for all $b \ge 1, q \ge 2$ (and line 496
     prints $+$ in place of $-$ before rearranging to line 498); see
     `Papers.arxiv_2401_02548.errata_sec5_lll_gamma_step_false`
     (`Papers/arxiv_2401_02548/MainTheorem.lean`, instantiated on the sampled partial linear space
     $(P, L)$ and an $8 b q^2$-line subset $X \subseteq L$ at $s = 3, a = 2^{10}\cdot 3, q = 2^{80}$).
   - **Formalization**: Setting $\gamma = 1/(64 s b k)$ gives
     $2\gamma\lambda \le \frac{1}{64s}\sum_{p \in P_X} |X_p|$, satisfies the first Lovász local
     lemma inequality for all $s \ge 3$ ($128 e s (8s)^{s+1} < 2^{40s^2}$), and yields
     $\frac{1}{32s}\sum_{p \in P_X} |X_p| - 2\gamma\lambda \ge \frac{1}{64s}\sum_{p \in P_X} |X_p| > 32 b q^2 \log q$
     (`Papers.arxiv_2401_02548.erdosRogers_le_primePow`).

3. **Section 5, Proof of Theorem 1 (`ErdosRogers-revised.tex`, line 493)**:
   - **Compiled statement**: Line 493 writes $|L| = |V(G)| = q^2(q^2 + q + 1)$ when introducing the
     binomial bound on $N = |\mathcal{X}|$.
   - **Discrepancy and counterexample**: The secant line count of the classical Hermitian unital
     $\mathcal{H}_q$ (and of $\mathcal{H}$ in Lemma 2(i), used in the binomial coefficient on
     line 494) is $q^2(q^2 - q + 1)$, which is strictly less than $q^2(q^2 + q + 1)$ for every
     prime power $q \ge 2$; see `Papers.arxiv_2401_02548.errata_sec5_hermitianUnital_secant_count_ne`
     (`Papers/arxiv_2401_02548/MainTheorem.lean`) on `Configuration.HermitianUnitalSecant τ`.
   - **Formalization**: `Configuration.natCard_hermitianUnitalSecant` and
     `Papers.arxiv_2401_02548.erdosRogers_le_primePow` use $|L| = q^2(q^2 - q + 1) < q^4$.

## Source & Attribution

- **Title**: *On the order of Erdős-Rogers functions*
- **Author(s)**: Dhruv Mubayi, Jacques Verstraete
- **Copyright**: Copyright © 2024 Dhruv Mubayi, Jacques Verstraete (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.02548v2 (`arXiv:2401.02548v2`, submitted `2024-01-04`, revised `2024-02-08`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

For integers $s \ge 2$ and $n \ge 1$, the Erdős–Rogers function $f_s(n)$ (`erdosRogers s n`) is the
maximum integer $m$ such that every $n$-vertex $K_{s+1}$-free simple graph contains an $m$-vertex
$K_s$-free induced subgraph. Mubayi and Verstraete establish the upper bound

$$f_s(n) = O(\sqrt{n}\,\log n)$$

for every fixed $s \ge 3$ (`erdosRogers_isBigO`), together with the explicit bound
$f_s(n) \le 2^{100s}\sqrt{n}\,\log n$ for all $s \ge 3$ and $n \ge 2$
(`erdosRogers_le_two_pow_mul_sqrt_mul_log`), improving prior polylogarithmic exponents by randomly
sampling points, point-centered $s$-colorings, and edges from the classical Hermitian unital
$\mathcal{H}_q$ in $\mathrm{PG}(2, q^2)$.

## Module & Declaration Map

All paper-specific declarations reside in `namespace Papers.arxiv_2401_02548` and are exported by
`Papers/arxiv_2401_02548.lean`. General projective-incidence prerequisites on O'Nan configurations,
$s$-fans, and classical Hermitian unitals live in
`PaperLib/Combinatorics/Configuration/HermitianUnital.lean`.

| Paper section / item | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Abstract, Section 1 (Introduction), & Notation: $G[X]$, $K_s$-free induced subgraphs, $f_s(n)$ | `Papers/arxiv_2401_02548/Defs.lean` | `HasCliqueFreeSubgraph`, `erdosRogers`, `induce_cliqueFree_iff`, `erdosRogers_spec`, `erdosRogers_le_iff`, `erdosRogers_mono_right`, `erdosRogers_le_of_exists_graph` |
| Section 2, Proposition 1 (Eq. (3)): Chernoff bound | `Papers/arxiv_2401_02548/ProbTools.lean` | `binomial_chernoff_gt_le`, `binomial_chernoff_lt_le`, `setBernoulli_card_filter_gt_le`, `setBernoulli_card_filter_lt_le` |
| Section 2, Proposition 2 (Eq. (4)) & Section 6 Appendix (Eqs. (11)–(13)): random $s$-partite graphs via Janson's inequality | `Papers/arxiv_2401_02548/ProbTools.lean` | `randomMultipartiteGraph`, `jansonMu`, `jansonTriangle`, `two_pow_two_mul_sub_three_mul_lt_jansonMu`, `jansonTriangle_lt_jansonMu`, `randomMultipartiteGraph_cliqueFree_prob_le` |
| Section 2, Proposition 3 (Eq. (5)): Lovász local lemma | `Papers/arxiv_2401_02548/ProbTools.lean` | `lovasz_local_lemma_avoid_pos`, `exists_forall_notMem_of_lovasz_local_lemma` |
| Section 3.1–3.2: Classical Hermitian unital $\mathcal{H}_q$, O'Nan configuration, Definition 1 ($s$-fan) | `PaperLib/Combinatorics/Configuration/HermitianUnital.lean` | `Configuration.HermitianUnitalPoint`, `Configuration.HermitianUnitalSecant`, `Configuration.IsONanConfig`, `Configuration.IsFan`, `Configuration.not_isONanConfig_hermitianUnital` |
| Section 3.2, Lemma 1: O'Nan-free dichotomy (concurrent lines or $s$-fan) | `PaperLib/Combinatorics/Configuration/HermitianUnital.lean`, `Papers/arxiv_2401_02548/GraphModel.lean` | `Configuration.hermitianUnital_concurrent_or_isFan`, `intersectionGraph_clique_concurrent_or_isFan_of_not_isONanConfig` |
| Section 4.1: Lemma 2, $X_p$, $P_X$, Lemma 3 (Eq. (6)) | `Papers/arxiv_2401_02548/PointSampling.lean` | `card_fans_containing_pair_le`, `exists_pointSample_hermitianUnital`, `exists_sampledPartialLinearSpace`, `concurrentLines`, `heavyPoints`, `card_concurrentLines_sum_gt`, `errata_lemma2_proof_factor_four_false` |
| Section 4.2: intersection graph $G$, property (A), $G_\chi$, property (B), $G_\rho$, $H = G_\rho \cap G_\chi$, joint probability space | `Papers/arxiv_2401_02548/GraphModel.lean` | `intersectionGraph`, `intersectionGraph_clique_concurrent_or_isFan_of_property`, `coloredSubgraph`, `coloredSubgraph_isNClique_isFan`, `edgeSampledSubgraph`, `sampledSubgraph`, `sampledSubgraph_isNClique_isFan`, `SampleSpace`, `sampleMeasure`, `iIndepFun_coordFun` |
| Section 4.3: $\Pi_p(X)$, $\hat{E}(X)$, $A_Y$, $A_{X,p}$, $A_X$, $A_K$, property (C), Lemma 4 (Eq. (7)) | `Papers/arxiv_2401_02548/BadSetBound.lean` | `disjointBlockFamily`, `edgeSupport`, `card_edgeSupport_le`, `badBlockEvent`, `badPointEvent`, `badSetEvent`, `badFanEvent`, `avoidance_implies_cliqueFree_and_subgraphs`, `badBlockEvent_prob_le`, `badSetEvent_prob_le`, `badFanEvent_prob_eq` |
| Section 5 & Section 1, Theorem 1 (Eq. (2)): LLL dependency bounds (Eqs. (8)–(10)), prime-power bound, explicit & asymptotic bounds | `Papers/arxiv_2401_02548/MainTheorem.lean` | `card_fans_not_disjoint_offDiagSym2_le`, `erdosRogers_le_primePow`, `erdosRogers_le_two_pow_mul_sqrt_mul_log`, `erdosRogers_isBigO`, `errata_sec5_lll_gamma_step_false`, `errata_sec5_hermitianUnital_secant_count_ne` |
