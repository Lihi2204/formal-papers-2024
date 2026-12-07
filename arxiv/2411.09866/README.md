# Power Allocation for Compute-and-Forward over Fading Channels (`arXiv:2411.09866v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, optimization problems, active-set and KKT
characterizations, ordering criteria, algorithms, and continuous-fading results of
*Power Allocation for Compute-and-Forward over Fading Channels* (`arXiv:2411.09866v1`), verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Power Allocation for Compute-and-Forward over Fading Channels*
- **Author(s)**: Lanwei Zhang, Jamie Evans, Jingge Zhu
- **Copyright**: Copyright © 2024 Lanwei Zhang, Jamie Evans, Jingge Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.09866 (`arXiv:2411.09866v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

The paper investigates optimal power allocation for the compute-and-forward (CF) relaying scheme
over $L$-user fast fading Gaussian multiple-access channels (MAC) with channel state information at
the transmitters and receiver, where the receiver decodes a predetermined integer linear
combination $\sum_{l=1}^L a_l \mathbf{x}_l$ of the transmitted lattice codewords.

All mathematical results from Sections II, III, and IV of `arXiv:2411.09866v1` are formalized
under standard Lean axioms inside `namespace Papers.arxiv_2411_09866`:

1. **Section II — Problem Formulation (`Papers/arxiv_2411_09866/Defs.lean`)**:
   - Canonical Euclidean vector carrier `Vec L := EuclideanSpace ℝ (Fin L)` with Hadamard product
     `hadamardProd`, elementwise square root `sqrtVec`, collinearity `AreCollinear`, and
     Cauchy–Schwarz misalignment
     $\epsilon(\mathbf{h}, \mathbf{a}) = \|\mathbf{h}\|^2 \|\mathbf{a}\|^2 -
     (\mathbf{h}^T \mathbf{a})^2$ (`misalignment`, `misalignment_nonneg`,
     `misalignment_eq_zero_iff`).
   - Generalized unequal-rate CF computation rate $R_{\mathrm{comp}}^{(l)}(\mathbf{h}, \mathbf{a},
     \mathbf{p}, \boldsymbol{\beta})$ (Equation (1), `userCompRate`), symmetric-rate CF computation
     rate $R_{\mathrm{comp}}(\mathbf{h}, \mathbf{a}, \mathbf{p})$ (Equation (2), `compRate`),
     unclipped rate $R_m(\mathbf{p}_m)$ (`rawRate`), ratio representation (Equation (26),
     `rawRate_eq_half_logb_div`), and fading average computation rate
     $R_{\mathrm{comp}}^{\mathrm{fading}}$ (Definition 1, Equations (3)–(4), `fadingCompRate`,
     `IsFeasibleFadingPolicy`, `IsOptimalFadingPolicy`).

2. **Section III-A1 & III-A3 — Discrete Fading Problem $DP1$, Active Sets, Compactness, and
   Lemmas 1–2 (`Papers/arxiv_2411_09866/Defs.lean`,
   `Papers/arxiv_2411_09866/DiscreteActiveSet.lean`)**:
   - Discrete $M$-state product distributions (`productStateProb`, `productStateVec`,
     `sum_productStateProb_eq_one`), problems $DP1$ (Equation (5)) and $DP2$ (Equation (6)),
     active sets $\mathcal{A}_{\mathbf{P}}$ (Definition 2, `activeSet`) and optimal active sets
     $\mathcal{A}^*$ (Definition 3, `IsOptimalActiveSet`), and Weierstrass compactness existence
     of optimal policies (`exists_isOptimalDP1Sym`, `exists_isOptimalDP1`).
   - Unconditional Remark 2 user-swap symmetry showing non-uniqueness of the optimal solution and
     optimal active set (`remark2Model`, `remark2_exists_nonunique_optimal`,
     `remark2_exists_nonunique_optimal_activeSet`).
   - Ray-scaling strict monotonicity $R_j(\alpha \mathbf{p}_j^*) > R_j(\mathbf{p}_j^*)$ for
     $\alpha > 1$ (`div_one_add_lt_mul_div_one_add_mul`, `rawRate_smul_gt_of_one_lt`,
     `rawRateSym_mul_gt_of_one_lt`), Lemma 1 (`\label{lem_optimal_active_set}`:
     `rawRateSym_pos_of_mem_activeSetSym_of_isOptimalDP1Sym`,
     `rawRate_pos_of_mem_activeSet_of_isOptimalDP1`, `rawRate_pos_of_mem_activeSet_trimPolicy`,
     and the $2 \times 2$ product-model asymmetric counterexample
     `lemma1_asymmetric_counterexample`), Lemma 2 (`\label{lem_simple_prob}`:
     `isOptimalDP2_of_isOptimalDP1`, `isOptimalDP2Sym_of_isOptimalDP1Sym`), and positive
     asymmetric computation rate on the bad set (`exists_asymmetric_rawRate_pos_on_badSet`).

3. **Section III-A2 — Symmetric Power Allocation Calculus, KKT Solution, and Theorems 1–2
   (`Papers/arxiv_2411_09866/KKT.lean`, `Papers/arxiv_2411_09866/SymmetricPolicy.lean`)**:
   - Symmetric problems $DP1^{(s)}$ (Equation (7)) and $DP2^{(s)}$ (Equation (8)), first and
     second derivatives of $R_m(P_m)$ (`rawRateSymDeriv`, `rawRateSymScaledDeriv`,
     `rawRateSymSecondDeriv`, Equation (12) `rawRateSymSecondDeriv_neg`,
     `eq12_printed_denom_ne_true_denom`), strict concavity, and first-order tangent bound
     (`rawRateSym_sub_le_deriv_mul`).
   - Closed-form KKT water-filling function $P_m^{\mathrm{KKT}}(\lambda)$ (`pKKT`, Equation (11)),
     quadratic KKT equation (Equation (16), `eq_optimal_solution_T3`), stationarity (Equation (15),
     `rawRateSymScaledDeriv_pKKT`), monotonicity, continuity, and $\sqrt{1/\lambda}$ growth
     (`pKKT_antitone`, `pKKT_strictAnti`, `continuousOn_pKKT`, `pKKT_ge_sqrt_inv_lam`,
     `tendsto_pKKT_nhdsWithin_zero`), unique multiplier existence (`existsUnique_kkt_multiplier`),
     and Lemma 3 (`\label{lem_optimal_solution_simple}`, Equations (9)–(18),
     `isOptimalDP2Sym_posPart_pKKT`, `eq_posPart_pKKT_of_isOptimalDP2Sym`,
     `lem_optimal_solution_simple`).
   - Good set $\mathcal{G}$ (Definition 4, `goodSet`) and bad set $\mathcal{B}$ (Definition 5,
     `badSet`), Theorem 1 (`\label{thm_noc1}`, `disjoint_activeSetSym_badSet_of_pos_rate`,
     `activeSetSym_subset_goodSet_of_pos_rate`, `thm_noc1`), tangent-gap function
     $l_m(x) = R_m(x) - R_m'(x) x$ (`tangentGap`, `tangentZeroLam`, `lambdaO`, `PbarO`), and
     Theorem 2 (`\label{thm_opt_large_p}`, Equations (19)–(25), `thm_opt_large_p`) proving
     $\mathcal{A}^* = \mathcal{G}$ and uniqueness of the optimal policy whenever
     $\bar{P} > \bar{P}_o$.

4. **Section III-B & III-C — Discrete Power Allocation Algorithms and Example 1
   (`Papers/arxiv_2411_09866/DiscreteAlgorithms.lean`)**:
   - Algorithm 1 bisection (`\label{algo_optimal_simple}`, `kktTotalPower`, `bisectStep`,
     `bisectIter`, `bisectMid`, `tendsto_bisectMid`), Algorithm A0 constant power
     (`\label{algo_const_power}`, `constPowerSym`, `constPowerAsym`), Algorithm A1 two-step
     water-filling (`\label{algo_water_filling}`, `wfPolicy1`, `wfSupport2`, `wfPolicy2`,
     `rawRateSym_pos_wfPolicy2_of_mem_wfSupport2`, `isOptimalDP1Sym_wfPolicy1_of_large_power`),
     Algorithm A2 ordering metrics $O_m^{(1)}$ (Equation (27), `orderMetric1`, `zeroRatePower`,
     `rawRateSym_zeroRatePower_eq_zero`, `zeroRatePower_lt_iff_orderMetric1_gt`) and $O_m^{(2)}$
     (Equation (28), `orderMetric2`, `tendsto_rawRateSym_atTop`) plus iterative shrinkage loop
     (`iterOrderSolveStep`, `iterOrderLoop`, `iterOrderAlgo`), Algorithm A3 exhaustive search
     (`\label{algo_exhaustive_search}`, `exhaustiveCand`, `exhaustiveSearch_isOptimalDP1Sym`), and
     Section III-C Example 1 (Tables I–II, `example1Model`, `goodSet_example1Model`,
     `PbarO_example1Model_lt`, `example1Model_nonvacuity`).

5. **Section IV — Continuous Fading Channels (`Papers/arxiv_2411_09866/ContinuousDefs.lean`,
   `Papers/arxiv_2411_09866/ContinuousCase.lean`)**:
   - Continuous problems $CP1$ (Equation (29)) and $CP2$ (Equation (30)), active domain
     $\mathcal{D}_A$ (`activeDomain`), reduction of $CP1$ to $CP2$ (`isOptimalCP2_of_isOptimalCP1`),
     continuous Lemma 1 and Theorem 1 from `IsOptimalCP1` (`ae_contRate_pos_of_isOptimalCP1`,
     `ae_mem_goodDomain_of_isOptimalCP1`), continuous KKT policy $P(\mathbf{h}, \mu)$ and a.e.
     uniqueness (Equations (31)–(33), `contPKKT`, `isOptimalCP2_contPKKT`,
     `eq_contPKKT_ae_of_isOptimalCP2`), Algorithm 2 continuous bisection
     (`\label{algo_optimal_simple_c}`, `contKKTTotalPower`, `contBisectStep`), $\sqrt{1/\mu}$
     integral divergence (`tendsto_integral_contPKKT_atZero`), good and bad domains
     $\mathcal{D}_G, \mathcal{D}_B$ (`goodDomain`, `badDomain`), Equations (34) and (35)
     (`eq_CP2_P_ineq`, `eq_CP2_P_ineq_iff_inv_mu_gt`, `ineq_mu_of_gap_le_one`,
     `ineq_mu_counterexample_of_gap_gt_one`), non-existence of a finite multiplier threshold keeping
     all of $\mathcal{D}_G$ active (`no_finite_mu_active_on_goodDomain`), the two-user
     half-Gaussian density (Equation (36), `halfGaussianPDF`, `halfGaussianModel`,
     `integral_halfGaussianPDF_eq_one`, `halfGaussian_no_finite_mu_active_on_goodDomain`), and
     Algorithm A4 iterative shaping (`\label{algo_iter_order_c}`, `shapingDomain1`,
     `shapingDomain2`, `contIterOrderInit`, `contIterOrderStep`).

## Section-to-Module Mapping

| Paper Section / Item | Lean Module | Primary Declarations |
| :--- | :--- | :--- |
| Section II, Eqs. (1)–(4), Def. 1 | `Papers/arxiv_2411_09866/Defs.lean` | `Vec`, `hadamardProd`, `sqrtVec`, `misalignment`, `userCompRate`, `compRate`, `rawRate`, `fadingCompRate`, `IsFeasibleFadingPolicy`, `IsOptimalFadingPolicy` |
| Section III, Eqs. (5)–(6), Defs. 2–5 | `Papers/arxiv_2411_09866/Defs.lean` | `DiscreteFadingModel`, `IsFeasibleDP1`, `dp1Obj`, `IsOptimalDP1`, `activeSet`, `IsOptimalActiveSet`, `IsFeasibleDP2`, `dp2Obj`, `IsOptimalDP2`, `goodSet`, `badSet`, `remark2Model` |
| Section III-A2, Eqs. (7)–(18), Lemma 3 | `Papers/arxiv_2411_09866/KKT.lean` | `kktD`, `kktB`, `kktC`, `rawRateSymDeriv`, `rawRateSymSecondDeriv`, `eq12_printed_denom_ne_true_denom`, `pKKT`, `existsUnique_kkt_multiplier`, `isOptimalDP2Sym_posPart_pKKT`, `lem_optimal_solution_simple` |
| Section III-A1, Lemmas 1–2, Remark 2, Section III-A3, Eq. (26) | `Papers/arxiv_2411_09866/DiscreteActiveSet.lean` | `rawRate_smul_gt_of_one_lt`, `rawRateSym_pos_of_mem_activeSetSym_of_isOptimalDP1Sym`, `rawRate_pos_of_mem_activeSet_of_isOptimalDP1`, `trimPolicy`, `lemma1_asymmetric_counterexample`, `isOptimalDP2_of_isOptimalDP1`, `exists_isOptimalDP1`, `remark2_exists_nonunique_optimal_activeSet`, `exists_asymmetric_rawRate_pos_on_badSet` |
| Section III-A2, Eqs. (19)–(25), Theorems 1–2 | `Papers/arxiv_2411_09866/SymmetricPolicy.lean` | `thm_noc1`, `thm_noc1_zero_rate_counterexample`, `trimPolicySym`, `thm_noc1_trimPolicySym`, `isOptimalDP2Sym_trimPolicySym`, `tangentGap`, `tangentZeroLam`, `lambdaO`, `PbarO`, `goodSetKKTPolicy`, `thm_opt_large_p` |
| Section III-B & III-C, Algos. 1, A0–A3, Eqs. (27)–(28), Tables I–II | `Papers/arxiv_2411_09866/DiscreteAlgorithms.lean` | `kktTotalPower`, `bisectIter`, `tendsto_bisectMid`, `constPowerSym`, `wfPolicy1`, `wfPolicy2`, `rawRateSym_pos_wfPolicy2_of_mem_wfSupport2`, `orderMetric1`, `zeroRatePower`, `orderMetric2`, `iterOrderAlgo`, `exhaustiveSearch_isOptimalDP1Sym`, `example1Model`, `PbarO_example1Model_lt`, `example1Model_nonvacuity` |
| Section IV, Eqs. (29)–(30), (36) defs | `Papers/arxiv_2411_09866/ContinuousDefs.lean` | `ContinuousFadingModel`, `IsFeasibleCP1`, `IsOptimalCP1`, `activeDomain`, `IsFeasibleCP2`, `IsOptimalCP2`, `goodDomain`, `badDomain`, `shapingDomain1`, `shapingDomain2`, `halfGaussianPDF`, `halfGaussianModel` |
| Section IV, Eqs. (31)–(36), Algos. 2, A4 | `Papers/arxiv_2411_09866/ContinuousCase.lean` | `isOptimalCP2_of_isOptimalCP1`, `ae_contRate_pos_of_isOptimalCP1`, `ae_mem_goodDomain_of_isOptimalCP1`, `contPKKT`, `isOptimalCP2_contPKKT`, `eq_contPKKT_ae_of_isOptimalCP2`, `contBisectStep`, `tendsto_integral_contPKKT_atZero`, `eq_CP2_P_ineq_iff_inv_mu_gt`, `ineq_mu_counterexample_of_gap_gt_one`, `no_finite_mu_active_on_goodDomain`, `integral_halfGaussianPDF_eq_one`, `halfGaussian_no_finite_mu_active_on_goodDomain`, `contIterOrderStep` |

## Formalization Notes

Three minor statement discrepancies in `arXiv:2411.09866v1` (`T_W_Com_v2.tex`) were observed during
formalization; each is accompanied by a compiling counterexample and sharp repaired theorem under
standard Lean axioms, and all downstream results remain valid:

1. **Lemma 1, Lemma 2, and Theorem 1 (`\label{lem_optimal_active_set}`, `T_W_Com_v2.tex:235-266, 381-386`)**:
   In the proof of Lemma 1, reallocating power from a state $i \in \mathcal{A}^*$ with
   $R_i(\mathbf{p}_i^*) \le 0$ to an active state $j$ with $R_j(\mathbf{p}_j^*) > 0$ via
   $\mathbf{p}_j' = \alpha \mathbf{p}_j^*$ ($\alpha > 1$) requires both strictly positive optimal
   average rate ($R_{\mathrm{avg}}^* > 0$, ensuring such a state $j$ exists) and elementwise
   support compatibility $(\alpha - 1) f_j \mathbf{p}_j^* \le f_i \mathbf{p}_i^*$.
   - When the optimal average rate is zero ($R_{\mathrm{avg}}^* = 0$, even with $\bar{P} > 0$ and
     $\mathcal{G} \ne \emptyset$), an untrimmed optimal symmetric policy can allocate positive
     power to bad-set states with $R_m < 0$, refuting unguarded symmetric Lemma 1, Lemma 2, and
     Theorem 1: `Papers.arxiv_2411_09866.thm_noc1_zero_rate_counterexample`
     (`SymmetricPolicy.lean`).
   - For asymmetric policies in $DP1$ even with $R_{\mathrm{avg}}^* > 0$, if user 2's budget is
     tight at state $j$ while user 1's optimal power at state $j$ is strictly interior, user 1 can
     leave unused slack power at a non-contributing state $i$ without affecting optimality:
     `Papers.arxiv_2411_09866.lemma1_asymmetric_counterexample` (on a $2 \times 2$ independent
     product discrete fading model, `DiscreteActiveSet.lean`).
   - Repaired statements: `rawRateSym_pos_of_mem_activeSetSym_of_isOptimalDP1Sym`,
     `isOptimalDP2Sym_of_isOptimalDP1Sym`, and `thm_noc1` (unconditional for $DP1^{(s)}$ whenever
     $R_{\mathrm{avg}}^* > 0$, plus `thm_noc1_of_exists_gt_zeroRatePower` when $\bar{P}$ exceeds
     the zero-rate threshold of some good state); `rawRate_pos_of_mem_activeSet_of_isOptimalDP1`
     (for $DP1$ under user-support compatibility); and unconditional Pareto trimming
     `trimPolicy` / `isOptimalDP1_trimPolicy` / `rawRate_pos_of_mem_activeSet_trimPolicy` (for
     $DP1$) and `trimPolicySym` / `isOptimalDP1Sym_trimPolicySym` / `thm_noc1_trimPolicySym` /
     `isOptimalDP2Sym_trimPolicySym` (for $DP1^{(s)}$, holding even when $R_{\mathrm{avg}}^* = 0$).

2. **Equation (12) (`T_W_Com_v2.tex:316-319`)**:
   Differentiating $R_m(P_m)$ twice yields
   $$R_m''(P_m) = -\frac{(\mathbf{h}_m^T \mathbf{a})^2 \bigl(2 d_m P_m + b_m\bigr)}{2 \ln 2 \cdot (1 + \|\mathbf{h}_m\|^2 P_m)^2 (\|\mathbf{a}\|^2 + \epsilon(\mathbf{h}_m, \mathbf{a}) P_m)^2},$$
   whereas the printed expression writes $(\|\mathbf{a}\|^2 + P_m \|\mathbf{h}_m\|^2)^2$ in the
   second factor of the denominator and omits the constant $1/(2\ln 2)$ factor. Since both factors
   are strictly positive whenever $\mathbf{h}_m^T \mathbf{a} \ne 0$, concavity ($R_m''(P_m) < 0$) is
   unaffected.
   - Witness of the printed vs. true denominator difference:
     `Papers.arxiv_2411_09866.eq12_printed_denom_ne_true_denom` (`KKT.lean`).
   - Exact second derivative and strict negativity: `hasDerivAt_rawRateSymDeriv` and
     `rawRateSymSecondDeriv_neg` (`KKT.lean`).

3. **Equation (35) (`\label{ineq_mu}`, `T_W_Com_v2.tex:821-826`)**:
   Substituting the continuous KKT power formula (Equation (31)) into the
   positive-rate inequality (Equation (34)) for $\epsilon(\mathbf{h}) \ne 0$
   gives
   $$1/\mu^* > \frac{(\mathbf{h}^T \mathbf{a})^2}{\bigl(\|\mathbf{h}\|^2 - \epsilon(\mathbf{h})\bigr)^2}$$
   with the denominator squared, rather than
   $(\mathbf{h}^T \mathbf{a})^2 / (\|\mathbf{h}\|^2 - \epsilon(\mathbf{h}))$. In the boundary
   regime $0 < \|\mathbf{h}\|^2 - \epsilon(\mathbf{h}) \le 1$ relevant to
   $\|\mathbf{h}\|^2 \to \epsilon(\mathbf{h})$, the squared denominator dominates the unsquared
   one (`ineq_mu_of_gap_le_one`), so the paper's conclusion that no finite $\mu^* > 0$ keeps all
   of $\mathcal{D}_G$ active holds unchanged (`no_finite_mu_active_on_goodDomain`,
   `halfGaussian_no_finite_mu_active_on_goodDomain`).
   - Counterexample when $\|\mathbf{h}\|^2 - \epsilon(\mathbf{h}) > 1$ (instantiated on
     `halfGaussianModel 1`): `Papers.arxiv_2411_09866.ineq_mu_counterexample_of_gap_gt_one`
     (`ContinuousCase.lean`).
   - Exact equivalence: `eq_CP2_P_ineq_iff_inv_mu_gt` and `eq_CP2_P_ineq_iff_inv_mu_gt_unified`
     (`ContinuousCase.lean`).

4. **Figures**: The six figures in `figures/` are empirical
   numerical simulation plots (average computation rate and power allocation vs. $\bar{P}$); none
   contain mathematical definitions or proof steps.
