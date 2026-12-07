# A Combinatorial Approach to Phase Transitions in Random Graph Isomorphism Problems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A combinatorial approach to phase transitions in random graph isomorphism problems* by Dimitris Diamantidis, Takis Konstantopoulos, and Linglong Yuan (`arXiv:2410.00214v2`, `isomphasetr_arxivV2.tex`).

## Formalization Notes

Source: Dimitris Diamantidis, Takis Konstantopoulos, and Linglong Yuan, *A combinatorial approach to phase transitions in random graph isomorphism problems*, `arXiv:2410.00214v2` (`isomphasetr_arxivV2.tex`).

All items below concern compiled mathematical statements or proof steps in `arXiv:2410.00214v2` under the paper's standing assumptions. Each discrepancy is paired with a compiling counterexample on canonical carriers in `Papers.arxiv_2410_00214` (`Errata.lean`, `AppendixExtrema.lean`, `FactorialAsymptotics.lean`) and with the corresponding amended statement proved under standard Lean axioms.

### 1. Converse Direction of Component-Class Nonemptiness (Lemma 3.6, `isomphasetr_arxivV2.tex` lines 981–984)

- **Compiled statement**: Lemma 3.6 states that for injections $f, g \in \mathscr{I}_{U,V}$, $\mathscr{C}_{j,k}(f, g) \neq \varnothing$ if and only if $k = j$ or $k = j + 1$.
- **Note**: On finite vertex sets $U, V$ with $2 \le |U| \le |V|$, the converse direction (`←`) does not hold in general: whether a given admissible class $(j, j)$ or $(j, j + 1)$ is inhabited depends on the path and cycle decomposition of $(f, g)$ (and $\mathscr{C}_{j,k}(f, g)$ is empty whenever $j > \binom{|U|}{2}$). Only the forward implication (`→`) is needed in the paper's subsequent arguments.
- **Counterexamples**: `erratum_classlem_converse_false_distinct` and `erratum_classlem_converse_false_succ` in `Papers/arxiv_2410_00214/Errata.lean` exhibit distinct injections `classlemEmbedF ≠ classlemEmbedG : Fin 3 ↪ Fin 4` ($2 \le |U| = 3 < |V| = 4$) with $1 \le j \le \binom{3}{2}$ for which `embedCompClass classlemEmbedF classlemEmbedG 2 2 = ∅` ($k = j$) and `embedCompClass classlemEmbedF classlemEmbedG 2 3 = ∅` ($k = j + 1$).
- **Formalization**: `embedCompClass_nonempty_imp` in `Papers/arxiv_2410_00214/EmbedAuxGraph.lean` proves `(embedCompClass f g j k).Nonempty → 1 ≤ j ∧ (k = j ∨ k = j + 1)`.

### 2. Pointwise Floor Lower Bound in Proof of Proposition 3.12(ii) (`isomphasetr_arxivV2.tex` lines 1585–1586 and 1608)

- **Compiled step**: In the proof of Proposition 3.12(ii), lines 1585–1586 write $m = \lfloor 2 \log_2 n + 1 - C_n / \log n \rfloor \ge 2 \log_2 n$ for $n$ large enough when $C_n \to \infty$ and $C_n / \log n \to 0$ (and line 1608 writes $m > 2 \log_2 n$).
- **Note**: Whenever $2 \log_2 n \in [2k, 2k + C_n / \log n)$ for an integer $k$, the quantity $2 \log_2 n + 1 - C_n / \log n$ lies in $(2k, 2k + 1)$, so its floor equals $2k$. Along $n_k = 2^k$ this gives $m(2^k) = 2k = 2 \log_2(2^k)$ (violating strict inequality), and along $n_k = 2^k + 1$ with $C_n = \log \log n$ this gives $m(2^k + 1) = 2k < 2 \log_2(2^k + 1)$ for all sufficiently large $k$.
- **Counterexamples**: `erratum_embedLowerSeq_not_eventually_gt_two_logb` and `erratum_embedLowerSeq_not_eventually_ge_two_logb` in `Papers/arxiv_2410_00214/Errata.lean`.
- **Formalization**: `two_logb_sub_lt_embedLowerSeq` (`2 * Real.logb 2 n - C n / Real.log n < embedLowerSeq C n`) and `eventually_two_logb_sub_one_lt_embedLowerSeq` (`2 * Real.logb 2 n - 1 < embedLowerSeq C n` eventually) in `Papers/arxiv_2410_00214/PhaseII.lean`, which yield the geometric-tail ratios in `tendsto_embedBoundS2_zero` (`Papers/arxiv_2410_00214/GraphEmbedding.lean`).

### 3. Overlap Terms in Lemma 4.4 (`isomphasetr_arxivV2.tex` lines 2021–2043)

- **Compiled statement**: Lemma 4.4 writes $2\binom{m}{2} - \binom{|Z|}{2}$ for the left vertex count, $2\binom{m}{2} - \binom{|\mathscr{Z}|}{2}$ for the right vertex count, $|\mathscr{Z}| + 2\binom{m}{2} - 2\binom{|Z|}{2}$ for the left degree-one vertex count, and $|\mathscr{Z}| + 2\binom{m}{2} - 2\binom{\mathscr{Z}}{2}$ for the right degree-one vertex count, where $Z = Z(f, g)$ is the pointwise agreement set and $\mathscr{Z} = \mathscr{Z}(f, g)$ is the edge agreement set.
- **Note**: By inclusion-exclusion on $\mathscr{P}_2(\mathrm{dom}\,f) \cup \mathscr{P}_2(\mathrm{dom}\,g)$ and $\mathscr{P}_2(\mathrm{ran}\,f) \cup \mathscr{P}_2(\mathrm{ran}\,g)$, the subtracted pair counts are $\binom{d}{2}$ with $d = |\mathrm{dom}\,f \cap \mathrm{dom}\,g|$ in the two left-side identities, and $\binom{r}{2}$ with $r = |\mathrm{ran}\,f \cap \mathrm{ran}\,g|$ in the two right-side identities (matching the expressions used immediately afterward in Corollary 4.5).
- **Counterexample**: `erratum_sigmaident_literal_rhs_false` in `Papers/arxiv_2410_00214/Errata.lean` constructs the identity and $3$-cycle partial injections `sigmaidentIdInj, sigmaidentCycleInj : PartialInj (Fin 4) (Fin 4) 3` on $\{0, 1, 2\}$ ($2 \le m = 3 < n = 4$), for which $|Z| = |\mathscr{Z}| = 0$ while $d = r = 3$, simultaneously refuting all four literal right-hand sides.
- **Formalization**: `card_commonLeftVerts_eq`, `card_commonRightVerts_eq`, `card_commonLeftDegOne_eq`, and `card_commonRightDegOne_eq` in `Papers/arxiv_2410_00214/CommonAuxGraph.lean`.

### 4. $(d, r)$-Dependence of Exact Prefactor in Lemma 4.10 (`isomphasetr_arxivV2.tex` lines 2260–2272 and 2571–2577)

- **Compiled statement**: Lemma 4.10 states that for $m = m(n) = O(\log n)$, there is a sequence $\chi(n) \to 1$ such that $|\mathscr{H}_{d,r}| / |\mathscr{J}_{U,V,m}|^2 = \chi(n) \binom{m}{d} \binom{m}{r} \frac{(m)_d (m)_r}{n^{d+r}}$ for all $d, r$ (applied on lines 2571–2577 with $\chi(n)$ independent of $d$ and $r$).
- **Note**: For any finite $n$ with $1 \le m(n)$ and $2 m(n) < n$, the exact normalized ratio prefactor $\chi_{d,r}(n, m)$ depends on $(d, r)$ (for example, $(d, r) = (1, 0)$ and $(d, r) = (0, 0)$ differ by the factor $n / (n - 2m + 1) > 1$), so a single $(d, r)$-independent sequence $\chi(n)$ cannot satisfy exact equality simultaneously for all $0 \le d, r \le m(n)$.
- **Counterexamples**: `not_exists_uniform_chi_fin6` in `Papers/arxiv_2410_00214/FactorialAsymptotics.lean` and `erratum_card3lem_no_uniform_equality_seq` in `Papers/arxiv_2410_00214/Errata.lean` (for $m(n) = \lfloor \log n \rfloor$).
- **Formalization**: `card_partialIsoPairSet_div_sq` and `tendsto_chiDR_of_isBigO_log` in `Papers/arxiv_2410_00214/FactorialAsymptotics.lean` establish the exact identity with `chiDR n (m n) d r → 1` for fixed $(d, r)$, while `chiDR_mem_Icc_chiLower_chiUpper`, `tendsto_chiLower_one`, and `tendsto_chiUpper_one` provide uniform $(d, r)$-independent lower and upper envelopes `chiLower n m ≤ chiDR n m d r ≤ chiUpper n m` converging to $1$ for all $0 \le d, r \le m$.

### 5. Boundary Corner Equations and Open-Region Infima in Appendix A (`isomphasetr_arxivV2.tex` lines 3309–3311, 3318, and 3333)

- **Compiled prose**: Lines 3309–3311 describe $(p^*, q^*)$ as the unique solution of the single equation $\tau_{1,2}(p, q) = \tau(p, q)^{3/2}$, and lines 3318 and 3333 write $\min_{(p,q) \in \mathbb{Y}} \lambda(p, q) = \lambda(p^*, q^*)$ and $\min_{(p,q) \in \mathbb{Y}} \gamma(p, q) = \gamma(p^*, q^*) = 1/2$.
- **Note**: In $(0, 1)^2$ (and even in $\{(p, q) \in (0, 1)^2 : p < q\}$), the single equation $\tau_{1,2}(p, q) = \tau(p, q)^{3/2}$ defines a curve; the corners $(p^*, q^*) = ((2 - \sqrt{2})/4, (2 + \sqrt{2})/4)$ and $(q^*, p^*)$ are the exact solutions in $(0, 1)^2$ of the joint system $\tau_{1,2}(p, q) = \tau_{2,1}(p, q) = \tau(p, q)^{3/2}$ (unique under $p < q$). Moreover, because $\mathbb{Y}$ is defined by strict inequality, $(p^*, q^*) \in \partial \mathbb{Y} \setminus \mathbb{Y}$, so $\lambda(p^*, q^*) = 1 / \log 4$ and $\gamma(p^*, q^*) = 1/2$ are infima (`sInf`) over $\mathbb{Y}$ rather than attained minima on $\mathbb{Y}$.
- **Counterexamples**: `erratum_corner_single_eq_not_unique`, `erratum_corner_single_eq_lt_not_unique`, `not_isLeast_lam_admissibleRegion`, and `not_isLeast_gammaParam_admissibleRegion` in `Papers/arxiv_2410_00214/AppendixExtrema.lean`.
- **Formalization**: `mem_Ioo_and_taujk_eq_rpow_iff_corners`, `mem_Ioo_and_taujk_eq_rpow_and_lt_iff_corner`, `csInf_lam_admissibleRegion`, and `csInf_gammaParam_admissibleRegion` in `Papers/arxiv_2410_00214/AppendixExtrema.lean`.

### 6. Second Derivative Expression for $W''(x)$ in Appendix A (`isomphasetr_arxivV2.tex` line 3353)

- **Compiled prose**: Line 3353 displays $W''(x) = \frac{2\lambda}{x^3}(\log x - x + \log(\pi^2) - 3/2) < 0$, followed on lines 3355–3356 by the numerical check $0.337877067 < 1$.
- **Note**: Differentiating $W'(x) = 1 + \frac{\lambda}{x}\left(2 + \frac{1}{x} - \frac{\log(2\pi x)}{x}\right)$ gives the constant $\log(2\pi) - 3/2 \approx 0.337877066$ rather than $\log(\pi^2) - 3/2 \approx 0.789459$.
- **Counterexample**: `erratum_lamWDeriv2_pi_sq_not_hasDerivAt` in `Papers/arxiv_2410_00214/Errata.lean` proves that the $\log(\pi^2)$ expression is never the derivative of `lamWDeriv p q` at any $x > 0$ for $(p, q) \in \mathbb{Y}$.
- **Formalization**: `lamWDeriv2`, `hasDerivAt_lamWDeriv`, and `lamWDeriv2_neg` in `Papers/arxiv_2410_00214/LambertW.lean`.

## Source & Attribution

- **Title**: *A combinatorial approach to phase transitions in random graph isomorphism problems*
- **Author(s)**: Dimitris Diamantidis, Takis Konstantopoulos, Linglong Yuan
- **Copyright**: Copyright © 2025 Dimitris Diamantidis, Takis Konstantopoulos, Linglong Yuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.00214 (`arXiv:2410.00214v2`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, corollaries, and main theorems of `arXiv:2410.00214v2` are formalized inside `namespace Papers.arxiv_2410_00214` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no open-conjecture hypotheses.

- **Graph embedding phase transition (Theorem 2.3 & Section 3)**: Sharp phase transition for induced-subgraph embeddability of $G(m(n), p)$ into an independent $G(n, 1/2)$ for every $p \in (0, 1)$ around $2 \log_2 n + 1 \mp C_n / \log n$ (`thm1_phase_transition`), via first-moment vanishing (`tendsto_integral_embedCount_embedUpperSeq`), bipartite auxiliary edge-graph path/cycle classification (`embedAuxGraph`, `embedAuxGraph_component_trichotomy`), combinatorial pair and component estimates (`card_embedPairSet`, `card_biUnion_embedPairAgreeSet_le`, `sub_card_embedComponents_ge`), and the non-asymptotic and asymptotic second-moment bounds (`second_moment_ratio_le_embedBoundS`, `tendsto_embedBoundS1_one`, `tendsto_embedBoundS2_zero`).
- **Common induced subgraph phase transition (Theorem 2.6 & Section 4)**: Sharp phase transition for $m(n)$-isomorphism between independent $G(n, p)$ and $G(n, q)$ random graphs across the admissible region $\mathbb{Y} = \{(p, q) \in (0, 1)^2 : \max(\tau_{1,2}(p, q), \tau_{2,1}(p, q)) < \tau(p, q)^{3/2}\}$ around the implicit threshold $m_*(n)$ solving $W(m_*(n)) = 4\lambda \log n + 2\lambda + 1$ (`thm2_phase_transition`), via Stirling expectation asymptotics (`tendsto_partialIsoExpect_div_stirlingB`, `tendsto_integral_partialIsoCount_commonUpperSeq`), bipartite auxiliary edge-graph identities (`commonAuxGraph`, `prob_both_isPartialIso_eq`, `sum_commonZigzag_diff_eq_int`, `sub_le_two_mul_sum_commonLeftSubOne`, `card_agreeEdgeSet_bounds`), correlation upper bounds (`prob_both_isPartialIso_div_le_thrice`, `prob_both_isPartialIso_div_le_shupeq`, `termT_le_termupeq1`, `termT_le_termupeq2`), and the five-region convex-quadratic analysis (`prop_allterms`, `tendsto_second_moment_ratio_partialIsoCount_one`).
- **Second-moment characterization of $\mathbb{Y}$ and Appendix A analysis (Section 5 & Appendix A)**: Exact characterization of $\mathbb{Y}$ and $(0, 1)^2 \setminus \mathbb{Y}$ by whether $\mathbb{E}[N^2] / (\mathbb{E}[N])^2 \to 1$ or $\to \infty$ along $m_-(n)$ (`propc_admissible_iff_tendsto_one`, `propc_not_admissible_iff_tendsto_atTop`), asymptotic expansion of $m_*(n)$ (`isBigO_mStar_sub_approx`), and closed-form corner and extremum analysis for $\mathbb{Y}$, $\lambda$, and $\gamma$ (`AppendixExtrema.lean`). Section 6 discusses open research directions (P1–P9) not assumed by any result of the paper.
- **Statement discrepancies**: Minor statement discrepancies in `arXiv:2410.00214v2` are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes` and `Errata.lean`.

## Module Map

Root export: `Papers/arxiv_2410_00214.lean`

- `Papers/arxiv_2410_00214/Defs.lean` — Graph isomorphism (`AreIsomorphic`), induced embeddability (`IsEmbeddable`, `embedCount`), $m$-isomorphism (`IsMIsomorphic`), partial injections (`PartialInj`), and `partialIsoCount`.
- `Papers/arxiv_2410_00214/Params.lean` — Coincidence probabilities `taujk`, `tau`, parameter `lam`, admissible region `admissibleRegion` ($\mathbb{Y}$), correlation parameters `omegaParam`, `betaParam`, `gammaParam`, threshold sequences `embedLowerSeq`, `embedUpperSeq`, and functions `lamW`, `lamR`.
- `Papers/arxiv_2410_00214/MeasureHelpers.lean` — Product Erdős–Rényi measure `pairGraphMeasure`, cylinder and swap identities, Paley–Zygmund second-moment inequality, Markov inequality, and embeddability monotonicity.
- `Papers/arxiv_2410_00214/LambertW.lean` — Derivatives, strict monotonicity, and concavity of `lamW`; implicit threshold `mStar` and asymptotic expansion `isBigO_mStar_sub_approx` (Lemma A.4), plus Appendix A results Lemma A.1, Corollary A.2, and Corollary A.3.
- `Papers/arxiv_2410_00214/AppendixExtrema.lean` — Appendix A boundary corners `(cornerP, cornerQ)` of $\mathbb{Y}$ and infima/suprema/boundary limits of $\lambda$ and $\gamma$.
- `Papers/arxiv_2410_00214/CombEstimates.lean` — Pair partitions and cardinalities for `embedPairSet` (Lemma 3.7), `embedPairAgreeSet` (Lemma 3.8), `PartialInj` (Eq. (4.1)), `partialIsoPairSet` (Lemma 4.7), and `partialIsoPairAgreeSet` (Lemma 4.8).
- `Papers/arxiv_2410_00214/FactorialAsymptotics.lean` — Falling-factorial asymptotics (Eq. (3.3)) and normalized partial-injection pair ratio `chiDR` with uniform envelopes `chiLower` and `chiUpper` (Lemma 4.10).
- `Papers/arxiv_2410_00214/BipartiteEdgeGraph.lean` — General bipartite degree-$\{1, 2\}$ auxiliary edge graphs, connected-component degree-one/degree-two balance identities, and product cylinder probability formula `bipartiteEdgeGraph_prob_all_eq`.
- `Papers/arxiv_2410_00214/BipartitePathsCycles.lean` — Spanning simple-path (`Walk.IsPath`) and simple-cycle (`Walk.IsCycle`) classification of connected components in bipartite degree-$\{1, 2\}$ graphs.
- `Papers/arxiv_2410_00214/PhaseII.lean` — Threshold sequence asymptotics, eventual gap dichotomy (Remark 2.4(iii)), Stirling approximation `stirlingB` (Eq. (4.5) and proof of Lemma 4.1), and Phase I/II expectation limits.
- `Papers/arxiv_2410_00214/EmbedAuxGraph.lean` — Embedding first moment (Eq. (3.2)), auxiliary edge graph `embedAuxGraph` (Definition 3.2, Lemma 3.5, Eq. (3.13)), forward component classification (Lemma 3.6), and component-class cardinality bounds (Lemma 3.10, Eqs. (3.18)–(3.23)).
- `Papers/arxiv_2410_00214/CommonAuxGraph.lean` — Common-subgraph first moment (Eq. (4.4)), auxiliary edge graph `commonAuxGraph` (Lemma 4.2, Proposition 4.3), component-class identities (Lemma 4.4, Corollary 4.5), and edge-agreement bounds (Lemma 4.6).
- `Papers/arxiv_2410_00214/GraphEmbedding.lean` — Section 3.1 Phase II lemma (Lemma 3.1), Proposition 3.11, Proposition 3.12(i)–(ii), Theorem 2.3, and non-vacuity witness.
- `Papers/arxiv_2410_00214/CommonSubgraphCorr.lean` — Pairwise correlation upper bounds (Lemma 4.11), normalized terms `termT`, and Lemma 4.12.
- `Papers/arxiv_2410_00214/CommonSubgraphTerms.lean` — Threshold sequences `commonLowerSeq` and `commonUpperSeq`, five-region convex-quadratic asymptotic bounds (Proposition 4.13(i)–(v)), and second-moment ratio convergence.
- `Papers/arxiv_2410_00214/CommonSubgraph.lean` — Equivalence of $n$-isomorphism and graph isomorphism, Lemma 4.1, Theorem 2.6, Proposition 5.1, and non-vacuity witnesses.
- `Papers/arxiv_2410_00214/Errata.lean` — Compiling counterexamples on canonical carriers for the statement discrepancies recorded in `## Formalization Notes`.
