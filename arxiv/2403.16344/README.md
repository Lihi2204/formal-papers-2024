# Percentile Optimization in Wireless Networks — Part I (`arXiv:2403.16344v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of `arXiv:2403.16344v1` (*"Percentile Optimization
in Wireless Networks- Part I: Power Control for Max-Min-Rate to Sum-Rate Maximization (and
Everything in Between)"*, Ahmad Ali Khan and Raviraj S. Adve) inside
`namespace Papers.arxiv_2403_16344`, exported via `Papers/arxiv_2403_16344.lean`.

## Formalization Notes

The notes below record statement discrepancies and boundary clarifications identified while formalizing
`bare_jrnl.tex` (`arXiv:2403.16344v1`, *"Percentile Optimization in
Wireless Networks- Part I: Power Control for Max-Min-Rate to Sum-Rate Maximization (and Everything
in Between)"*, Ahmad Ali Khan and Raviraj S. Adve) in Lean 4 under standard Lean axioms. Each item
cites the exact compiled TeX location in `arXiv:2403.16344v1` together with both a machine-checked
counterexample to the literal statement under the standing assumptions and the amended statement
proved in `namespace Papers.arxiv_2403_16344`.

### 1. Tied Noise Variances in Parallel Gaussian LqP Rate Optimization (Section III-D, Remark 5)

- **Compiled source location (`arXiv:2403.16344v1`)**: `bare_jrnl.tex`, Section III-D, Remark 5
  (`\label{PPR_zero_rates}`, lines 466–471), under the standing weak descending-noise ordering
  $z_1 \ge z_2 \ge \cdots \ge z_K > 0$ from Section III-A (lines 346–348).
- **Source statement**: For an optimal solution to Problem (10)
  (`\label{PPR_problem_interference_free}`, Eqs. `(10a)–(10c)`), the user-indexed rates satisfy
  $r_{1,\mathrm{opt}} = r_{2,\mathrm{opt}} = \cdots = r_{K_q - 1,\mathrm{opt}} = 0$.
- **Discrepancy and counterexample**: When noise variances tie ($z_j = z_k$), permuting power
  allocations among tied users preserves feasibility and every order statistic of the achieved rate
  vector, so globally LqP-optimal allocations need not assign zero power specifically to user
  indices $1, \ldots, K_q - 1$. In `LeastPercentileRate.lean`,
  `Papers.arxiv_2403_16344.parallelLqPObj_tie_counterexample` verifies that for $K = 3$,
  $q = 50$ ($K_q = 2$), $z = (1, 1, 1)$ (satisfying $z_1 \ge z_2 \ge z_3 > 0$), and $P_{\max} = 2$,
  the allocation $p = (1, 0, 1)$ maximizes the LqP objective over `parallelFeasibleSet 3 2` while
  achieving $r_1(p) = \log 2 \ne 0$.
- **Formalized resolution (`LeastPercentileRate.lean`)**:
  1. `Papers.arxiv_2403_16344.incSort_parallelRate_eq_zero_of_isMaxOn_parallelLqPObj` proves
     unconditionally (for any positive noise vector $z_k > 0$) that the $K_q - 1$ smallest sorted
     rates $r^\uparrow_1(p) = \cdots = r^\uparrow_{K_q - 1}(p) = 0$ vanish at every LqP maximizer.
  2. `Papers.arxiv_2403_16344.parallelRate_eq_zero_of_isMaxOn_parallelLqPObj_of_strictAnti` proves
     that under strict descending noise $z_1 > z_2 > \cdots > z_K > 0$, every LqP maximizer
     satisfies the user-indexed identity $r_1(p) = \cdots = r_{K_q - 1}(p) = 0$.
  3. `Papers.arxiv_2403_16344.exists_isMaxOn_parallelLqPObj_zero_rates_of_antitone` proves that
     under weak descending noise $z_1 \ge z_2 \ge \cdots \ge z_K > 0$, there exists an LqP maximizer
     satisfying $r_1(p) = \cdots = r_{K_q - 1}(p) = 0$, which suffices for the optimal-value
     equivalence in Remark 6 (`Papers.arxiv_2403_16344.parallelLqPOptVal_eq_parallelTailMinRateOptVal`).

### 2. Diagonal Second Derivative Sign in the Graph-to-Channel Reduction (Appendix A, Eq. (31))

- **Compiled source location (`arXiv:2403.16344v1`)**: `bare_jrnl.tex`, Appendix A, Eq. (31) (`\label{Hessian_graph_component}`, lines 964–968).
- **Source statement**: Eq. (31) writes the diagonal second derivative of the induced cell-edge
  component sum-rate $f_{K_q}^{\mathcal{C}_{K - K_q + 1}}$ with respect to $p_k$ (printing
  $(v_k, v_j)$ literally in the inner denominator sum where $(v_l, v_j)$ is intended) as
  $$
  -\frac{1}{\bigl(p_k + L + L K_q^2 \sum_{(v_k, v_j)} p_j\bigr)^2}
  + \sum_{(v_k, v_j)} \frac{1}{\bigl(K_q^{-2} + \sum_{(v_k, v_j)} p_j\bigr)^2},
  $$
  and concludes that whenever the induced component is connected (so user $k$ has at least one
  neighbor) and $L > K_q$, $\partial^2 f / \partial p_k^2 \ge 0$ everywhere on $[0, 1]^K$.
- **Discrepancy and counterexample**: Differentiating each neighbor's rate
  $\log(1 + p_j / (L + L K_q^2 \sum_{l \sim j} p_l)) =
  \log(p_j + L + L K_q^2 \sum_{l \sim j} p_l) - \log(L + L K_q^2 \sum_{l \sim j} p_l)$ twice with
  respect to $p_k$ yields the difference of two squares rather than a single positive reciprocal
  square (and the denominator constant after dividing out $L K_q^2$ is $K_q^{-2}$ in both terms,
  vanishing identically when $p_j = 0$). Consequently, when all neighbors of $v_k$ transmit at zero
  power ($p_j = 0$), the neighbor terms cancel to $0$ and the true second derivative equals
  $-1 / (p_k + L)^2 < 0$. In `GraphReduction.lean`,
  `Papers.arxiv_2403_16344.edgeGraphSumRate_secondDeriv_neg_witness` verifies this negative second
  derivative on a connected 2-vertex graph (`⊤ : SimpleGraph (Fin 2)`) at $(1/2, 0)$ with
  $L = 3 > 2$.
- **Formalized resolution (`GraphReduction.lean`)**: Following the stationarity argument of Luo and
  Zhang (*IEEE J. Sel. Top. Signal Process.*, 2008, Theorem 1; DOI `10.1109/JSTSP.2007.914876`),
  at any maximizer of the induced sum-rate on $[0, 1]^m$, if a coordinate $p_k \in (0, 1)$ were
  strictly interior, first-order stationarity $\partial f / \partial p_k = 0$ would force at least
  one neighbor $v_j$ to have positive power, which for $L > m \ge 2$ makes the exact second
  derivative strictly positive at $p_k$, contradicting local maximality.
  `Papers.arxiv_2403_16344.isMaxOn_edgeGraphSumRate_binary` proves unconditionally that the
  maximum over $[0, 1]^m$ is attained at a binary vector in $\{0, 1\}^m$ for every simple graph
  $H$ on $m \ge 2$ vertices (connected or disconnected).

### 3. Strict vs. Non-Strict Optimal Value Bound in Appendix A (Appendix A, Eq. (33a–b))

- **Compiled source location (`arXiv:2403.16344v1`)**: `bare_jrnl.tex`, Appendix A, Eq. (33a–b) (`\label{bound_line1}`, lines 981–986).
- **Source statement**: Eq. (33a–b) writes the optimal objective value $f^{\mathrm{opt}}$ as a
  strict inequality $f^{\mathrm{opt}} < |I_{\mathcal{C}_{K - K_q + 1}}| \log(1 + 1 / L)$.
- **Discrepancy and counterexample**: Evaluating the binary indicator power vector of any maximum
  independent set $I$ achieves zero mutual interference on $I$ and therefore attains equality
  $f^{\mathrm{opt}} = |I| \log(1 + 1 / L)$, contradicting a literal strict inequality
  $f^{\mathrm{opt}} < |I| \log(1 + 1 / L)$. In `GraphReduction.lean`,
  `Papers.arxiv_2403_16344.edgeGraphSumRate_indepNum_witness` proves universally for every
  finite simple graph $H : \mathrm{SimpleGraph}\,(\mathrm{Fin}\,m)$ and noise scale $L : \mathbb{R}$
  that there exists an independent set $S$ with $|S| = \alpha(H)$ whose binary indicator vector
  attains `edgeGraphSumRate H L (fun u ↦ if u ∈ S then 1 else 0) = H.indepNum * Real.log (1 + 1 / L)`.
- **Formalized resolution (`GraphReduction.lean` & `StrongNPHardness.lean`)**:
  `Papers.arxiv_2403_16344.edgeGraphSumRate_lt_of_not_isIndepSet` proves the strict upper bound
  for every binary support $S$ that is *not* an independent set, and
  `Papers.arxiv_2403_16344.sSup_graphChannel_shortTermSLqPObj` establishes the exact optimal SLqP
  value $\sup_{p \in [0, 1]^K} f_{K_q}(r(p)) = \alpha(H) \log(1 + 1 / L)$, from which Theorem 1
  (`Papers.arxiv_2403_16344.shortTermSLqPNonMinUnaryLanguage_isNPHard` and
  `Papers.arxiv_2403_16344.shortTermSLqPUnaryLanguage_isNPHard`) follows cleanly.

### 4. Boundary Non-Differentiability of the QFT Minorant at Zero Power (Section IV-B, Theorem 4 & Appendix C)

- **Compiled source location (`arXiv:2403.16344v1`)**: `bare_jrnl.tex`, Section IV-B, Theorem 4
  (`\label{QFT_convergence}`, lines 672–674) and Appendix C (`\label{MM_proof}`, Condition 2 at
  lines 1033–1036 and verification step 2 at line 1058).
- **Source statement**: Appendix C verifies Condition 2—equality of lower directional derivatives
  $f'(p[i], d) = g'(p[i]; d \mid p[i])$ over all feasible directions $p[i] + d \in \mathcal{P}$—at
  every point of $\mathcal{P} = [0, P_{\max}]^K$ by appealing to zero minorizer gap ($c[i] = 0$),
  and Theorem 4 concludes directional stationarity unconditionally on $[0, P_{\max}]^K$.
- **Discrepancy and counterexample**: Zero minorizer gap at $p[i]$ implies directional-derivative
  matching only when the minorant is directionally differentiable with matching first-order
  expansion; however, the QFT auxiliary rate $\hat{r}_k(x_k, p)$ in Eq. (19) contains
  $2 x_k \sqrt{A_k(p)} = 2 x_k |h_{k \to k}| \sqrt{p_k}$. At a boundary coordinate with $p_k = 0$
  and $h_{k \to k} \ne 0$, the optimal auxiliary variable $x_{k,\mathrm{opt}}(0) = 0$ annihilates
  the fixed-$x$ QFT minorant $p' \mapsto \hat{r}_k(0, p') \equiv 0$, so $g'(0; d \mid 0) = 0$,
  whereas the true rate $r_k(t d) = \log(1 + t d_k |h_{k \to k}|^2 / (\sigma^2 + O(t)))$ has
  strictly positive directional derivative $d_k |h_{k \to k}|^2 / \sigma^2 > 0$ for $d_k > 0$.
  Moreover, $p = 0$ is a fixed point of Algorithm 1 (`x = 0`, and every $p' \in \mathcal{P}$
  maximizes the identically zero surrogate) without being a directional stationary point of
  Problem (13). `Papers.arxiv_2403_16344.qft_zero_boundary_counterexample` in `Convergence.lean`
  machine-checks this boundary example for $K = 3$, $q = 60$ ($K_q = 2$), the all-nonzero-gain
  channel with $h_{kk} = 1$ and $h_{jk} = 1/2$ ($j \ne k$), $\sigma^2 = 1$, $P_{\max} = 1$,
  constant QFT orbit $x \equiv 0, p \equiv 0 \to 0$, and feasible direction $d = (1, 1, 1)$.
- **Formalized resolution (`Convergence.lean`)**:
  1. `Papers.arxiv_2403_16344.qft_lowerDiniDeriv_eq`,
     `Papers.arxiv_2403_16344.qft_clusterPt_stationary`, and
     `Papers.arxiv_2403_16344.qft_tendsto_stationary` prove directional-derivative matching and
     directional stationarity at every cluster point $p^*$ satisfying the sharp active-link
     regularity condition $\forall k,\, p^*_k > 0 \lor h_{k \to k} = 0$ (while Algorithm 1
     monotonicity and objective convergence in `Papers.arxiv_2403_16344.qft_monotone` and
     `Papers.arxiv_2403_16344.qft_tendsto_obj` hold unconditionally on $[0, P_{\max}]^K$).
  2. By contrast, the LFT auxiliary rate $\check{r}_k(x_k, p)$ in Eq. (27) is smooth in $p$ across
     the boundary $p_k = 0$ whenever $\sigma^2 > 0$, so Theorem 7
     (`Papers.arxiv_2403_16344.lft_convergence`) holds unconditionally on the entire closed box
     $[0, P_{\max}]^K$, including boundary points with zero user powers.

## Source & Attribution

- **Title**: *Percentile Optimization in Wireless Networks- Part I: Power Control for Max-Min-Rate to Sum-Rate Maximization (and Everything in Between)*
- **Author(s)**: Ahmad Ali Khan, Raviraj Adve
- **Copyright**: Copyright © 2024 Ahmad Ali Khan, Raviraj Adve (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.16344 (`arXiv:2403.16344v1`); DOI: https://doi.org/10.1109/TSP.2024.3372250; arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, properties, remarks, lemmas, algorithms, theorems, and appendix
proofs in the compiled source `bare_jrnl.tex` (`arXiv:2403.16344v1`,
Sections II–IV and Appendices A–C; empirical simulation plots in Sections III-C and IV-C have no
theorem statements) are formalized with zero `sorry`s under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero external megatheorem axioms and zero conditional
conjecture hypotheses.

Canonical shared carriers reused across `Mathlib`, `TauCeti`, and `PaperLib`:
- Order statistics, prefix sums, and Ordered Weighted Averaging (OWA) operators:
  `TauCeti.incSort`, `TauCeti.decSort`, `TauCeti.prefixSum`, `Optimization.owaOp`, and
  `Optimization.kAvgOwaWeights` (`PaperLib.Analysis.Convex.Majorization`,
  `PaperLib.Optimization.FairAggregation.Owa`).
- Nonsmooth directional derivatives: `lowerDiniDeriv`
  (`PaperLib.Analysis.Convex.LowerDiniSubgradient`).
- Graphs, independent sets, and Turing-machine polynomial-time complexity:
  `SimpleGraph`, `SimpleGraph.IsIndepSet`, `SimpleGraph.indepNum`,
  `Computability.IndependentSetInstance`, `Computability.independentSetLanguage`,
  `Computability.threeSATLanguage`, `Computability.ComputableInPolyTime`,
  `Computability.PolyTimeManyOneReducible`, and `Computability.IsNPHard`
  (`Mathlib.Combinatorics.SimpleGraph.Clique`,
  `PaperLib.Computability.Complexity.IndependentSet`,
  `PaperLib.Computability.Complexity.CookLevin.Reduction`,
  `PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine`).

## Module Structure

| Module | Source Coverage (`bare_jrnl.tex`, `arXiv:2403.16344v1`) | Key Formalized Results |
|:--- |:--- |:--- |
| `Defs.lean` | Section II-A (Eqs. (1)–(5)) & Sections III–IV problem carriers (Eqs. (6)–(7), (10), (12)–(13), (20a–b)) | `percentileNum`, `sgqp`, `slqp`, `slqp_eq_mul_owaOp_kAvgOwaWeights`, `sgqp_eq_sup'_binaryWeightFinset`, `slqp_eq_inf'_binaryWeightFinset`, `parallelRate`, `parallelFeasibleSet`, `interfRate`, `shortTermFeasibleSet`, `shortTermSLqPObj` |
| `PercentileProperties.lean` | Section II-B (Properties 1–7) | `convexOn_sgqp`, `concaveOn_slqp`, `sgqp_mono`, `slqp_mono`, `sgqp_percentile_special_cases`, `slqp_percentile_special_cases`, `not_differentiableAt_zero_sgqp`, `not_differentiableAt_zero_slqp`, `sgqp_eq_neg_slqp_neg`, `slqp_and_sgqp_ordering` |
| `ParallelGaussian.lean` | Section III-A (Remarks 1–4) | `exists_isMaxOn_parallelSLqPObj`, `isMaxOn_parallelSLqPObj_percentile_special_cases`, `concaveOn_parallelSLqPObj`, `parallelSLqPOptVal_mono`, `incSort_parallelRate_eq_of_isMaxOn_parallelSLqPObj`, `parallelRate_eq_of_isMaxOn_parallelSLqPObj` |
| `LeastPercentileRate.lean` | Section III-D (Remarks 5–6) | `exists_isMaxOn_parallelLqPObj`, `incSort_parallelRate_eq_zero_of_isMaxOn_parallelLqPObj`, `parallelLqPObj_tie_counterexample`, `parallelRate_eq_zero_of_isMaxOn_parallelLqPObj_of_strictAnti`, `exists_isMaxOn_parallelLqPObj_zero_rates_of_antitone`, `parallelLqPOptVal_eq_parallelTailMinRateOptVal`, `isMaxOn_parallelLqPObj_iff_parallelTailMinRateObj_of_strictAnti` |
| `ShortTermProperties.lean` | Section IV-A (Remark 7 & Eqs. (14)–(15)) | `exists_not_concaveOn_and_not_convexOn_shortTermSLqPObj`, `not_differentiableOn_shortTermSLqPObj_unitDiag`, `not_contDiffOn_shortTermSLqPObj_unitDiag`, `smoothHypographSet`, `card_smoothHypograph_constraints`, `contDiffOn_infty_subsetSum_interfRate`, `isMaxOn_smoothHypographSet_iff`, `sSup_smoothHypographSet_eq` |
| `GraphReduction.lean` | Appendix A (graph-to-channel reduction, Eqs. (29), (31)–(33)) | `graphChannel`, `edgeGraphSumRate`, `shortTermSLqPObj_le_clampCenterPower`, `shortTermSLqPObj_eq_edgeGraphSumRate`, `edgeGraphSumRate_secondDeriv_neg_witness`, `isMaxOn_edgeGraphSumRate_binary`, `edgeGraphSumRate_indepNum_witness`, `edgeGraphSumRate_lt_of_not_isIndepSet`, `sSup_graphChannel_shortTermSLqPObj` |
| `StrongNPHardness.lean` | Section IV-A (Theorem 1) & Appendix A complexity conclusion | `ShortTermSLqPInstance`, `encodeShortTermSLqPUnary`, `shortTermSLqPUnaryLanguage`, `shortTermSLqPNonMinUnaryLanguage`, `independentSetToShortTermSLqPReal_mem_nonMin_iff`, `computableInPolyTime_independentSetToShortTermSLqP`, `shortTermSLqPNonMinUnaryLanguage_isNPHard`, `shortTermSLqPUnaryLanguage_isNPHard`, `exists_mem_and_not_mem_shortTermSLqPNonMinUnaryLanguage` |
| `FractionalTransforms.lean` | Section IV-B & Appendix B (Lemma 1, Theorems 2, 5, 6, Remarks 8–10) | `quadFracAux_isMaxOn_iff`, `qft_isMaxOn_iff`, `qft_sSup_eq`, `exists_infinite_qftAuxObj_maximizers_ne_qftOptX`, `qftAuxObj_full_eq_shortTermSLqPObj_iff_eq_qftOptX`, `concaveOn_qftAuxObj`, `logFracAux_isMaxOn_iff`, `lft_isMaxOn_iff`, `lft_sSup_eq`, `concaveOn_lftAuxObj` |
| `MinorizationMaximization.lean` | Appendix C (non-smooth cyclic MM framework) | `directionalStationarySet`, `mm_monotone_tendsto_and_clusterPt`, `mm_local_clusterPt_stationary`, `mm_global_convergence`, `isCompact_shortTermSLqPObj_superlevel`, `hasFDerivAt_interfRate`, `hasFDerivAt_qftAuxRate_qftOptX`, `hasFDerivAt_lftAuxRate_lftOptX` |
| `Convergence.lean` | Section IV-B (Algorithms 1–2, Theorems 3, 4, 7) | `IsQFTOrbit`, `exists_isQFTOrbit`, `qft_monotone`, `qft_tendsto_obj`, `qft_zero_boundary_counterexample`, `qft_clusterPt_stationary`, `qft_tendsto_stationary`, `IsLFTOrbit`, `exists_isLFTOrbit`, `lft_convergence`, `multiuser_qft_lft_nonvacuity_witness` |
