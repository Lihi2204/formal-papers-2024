# LinSATNet: The Positive Linear Satisfiability Neural Networks

## Formalization Notes

All citations below refer to the compiled source `example_paper.tex` of Runzhong Wang, Yunhao Zhang, Ziao Guo, Tianyi Chen, Xiaokang Yang, and Junchi Yan, *"LinSATNet: The Positive Linear Satisfiability Neural Networks"* (`arXiv:2407.13917v1`).

---

### 1. Index-Switching Term and Column-Support Condition in Lemma 3.4 and Appendix B

- **Source location (`arXiv:2407.13917v1`)**: Section 3.2, Lemma 3.4 (lines 330–336); Appendix B (Eqs. (31)–(34), lines 797–822).
- **Note**:
  1. For $\eta = (t \bmod k) + 1$ and $\eta' = ((t + 1) \bmod k) + 1$ (in 1-based indexing), the second identity of Lemma 3.4 and Eq. (32) in Appendix B states
     $$D(\mathbf{Z}, \mathbf{\Gamma}^{\prime(t)}, \eta) - D(\mathbf{Z}, \mathbf{\Gamma}^{(t+1)}, \eta') = D_{\mathrm{KL}}(\pi_{\mathbf{u}_\eta} \,\|\, \pi_{\mathbf{u}_\eta^{(t)}}),$$
     and Appendix B (Eq. 34, line 820) sums this relation over $t = 0, \dots, T$ assuming intermediate terms telescope to $D(\mathbf{Z}, \mathbf{\Gamma}^{(0)}, 1) - D(\mathbf{Z}, \mathbf{\Gamma}^{(T+1)}, 1)$. In fact, the column step at iteration $t$ normalizes with respect to $\mathbf{u}_\eta$ rather than $\mathbf{u}_{\eta'}$, so
     $$D(\mathbf{Z}, \mathbf{\Gamma}^{\prime(t)}, \eta) - D(\mathbf{Z}, \mathbf{\Gamma}^{(t+1)}, \eta) = D_{\mathrm{KL}}(\pi_{\mathbf{u}_\eta} \,\|\, \pi_{\mathbf{u}_\eta^{(t)}}).$$
     When $\mathbf{u}_{\eta'} \neq \mathbf{u}_\eta$, the left-hand side of Eq. (32) differs from $D_{\mathrm{KL}}(\pi_{\mathbf{u}_\eta} \,\|\, \pi_{\mathbf{u}_\eta^{(t)}})$ by the switching term
     $$D(\mathbf{Z}, \mathbf{\Gamma}^{(t+1)}, \eta) - D(\mathbf{Z}, \mathbf{\Gamma}^{(t+1)}, \eta'),$$
     which can be negative and larger in magnitude than $D_{\mathrm{KL}}(\pi_{\mathbf{u}_\eta} \,\|\, \pi_{\mathbf{u}_\eta^{(t)}})$.
  2. In the first identity of Lemma 3.4 (Appendix B, Eq. 31, line 800), the derivation uses $\sum_{i=1}^m v_{\eta, i}^{(t)} = \sum_{j=1}^n u_{\eta, j} \sum_{i=1}^m \Gamma_{i,j}^{(t)} = h_\eta$. When $u_{\eta, j} = 0$ is permitted with support varying across $\eta$, column normalization is skipped on columns where $u_{\eta', j} = 0$, so $\sum_{i=1}^m \Gamma_{i,j}^{(t)}$ need not equal $1$ on columns where $u_{\eta, j} > 0$, and $D(\mathbf{Z}, \mathbf{\Gamma}^{(t)}, \eta)$ need not be nonnegative unless $\mathbf{u}_\eta > 0$ entrywise or all $\mathbf{u}_\eta$ share the same support.
- **Lean counterexample (`Papers/arxiv_2407_13917/Counterexamples.lean`)**:
  - `Papers.arxiv_2407_13917.lemma34_col_step_counterexample` constructs the strictly positive, balanced, feasible `2 × 2` instance
    $$\mathbf{S} = \begin{bmatrix} 3 & 1 \\ 1 & 3 \end{bmatrix}, \quad \mathbf{u}_1 = \begin{bmatrix} 2 \\ 1 \end{bmatrix}, \quad \mathbf{v}_1 = \begin{bmatrix} 3/2 \\ 3/2 \end{bmatrix}, \quad \mathbf{u}_2 = \begin{bmatrix} 1 \\ 2 \end{bmatrix}, \quad \mathbf{v}_2 = \begin{bmatrix} 3/2 \\ 3/2 \end{bmatrix}, \quad \mathbf{Z} = \begin{bmatrix} 1/2 & 1/2 \\ 1/2 & 1/2 \end{bmatrix},$$
    and proves that at $t = 0$ ($\eta = 1$, $\eta' = 2$),
    $$D(\mathbf{Z}, \mathbf{\Gamma}^{\prime(0)}, 1) - D(\mathbf{Z}, \mathbf{\Gamma}^{(1)}, 2) = \frac{1}{6}\log\!\left(\frac{1838265625}{2519337249}\right) < 0,$$
    whereas
    $$D_{\mathrm{KL}}(\pi_{\mathbf{u}_1} \,\|\, \pi_{\mathbf{u}_1^{(0)}}) = \frac{1}{3}\log\!\left(\frac{42875}{42471}\right) > 0.$$
- **Amended formalization (`Papers/arxiv_2407_13917/Convergence.lean`)**:
  - `matrixKLDiv_sub_halfSeq` and `matrixKLDiv_sub_halfSeq_of_same_support` prove the row-step KL identity under $\mathbf{u}_\eta > 0$ or common column support across $\eta$.
  - `matrixKLDiv_halfSeq_sub_succ` proves the exact column-step identity with $\eta$ on both divergence terms, `matrixKLDiv_telescoping_with_switch` records the exact finite-sum telescoping identity including the switching terms, and `matrixKLDiv_halfSeq_sub_succ_of_const_U` / `matrixKLDiv_telescoping_of_const_U` recover the switching-free identities when $\mathbf{u}_\eta$ is independent of $\eta$.

---

### 2. Non-Convergence of Multi-Set Sinkhorn for $k \ge 2$ Without Scale-Invariance

- **Source location (`arXiv:2407.13917v1`)**: Section 3.2, Theorem 3.2 (lines 314–317) and Corollary 3.5 (lines 350–353); Appendix C, Section C.3, Eq. (38) (lines 894–896).
- **Note**: Theorem 3.2, Corollary 3.5, and Eq. (38) state that for any $\delta > 0$ (respectively $\epsilon > 0$), multi-set Sinkhorn (Algorithm 2) returns an iterate $\mathbf{\Gamma}^{(t)}$ or $\mathbf{\Gamma}^{\prime(t)}$ with active marginal KL divergence $\le \delta$ (respectively $L_1$ error $\le \epsilon$) in $\mathcal{O}(k \log(\Delta/\alpha)/\delta)$ (respectively $\mathcal{O}(\hat{h}^2 k \log(\Delta/\alpha)/\epsilon^2)$) iterations. Because the switching terms in Item 1 need not vanish when $k \ge 2$, the sequence $\mathbf{\Gamma}^{(t)}$ need not converge to a joint feasible plan even when all inputs are strictly positive and feasible (or even when $u_{\eta, j} \in \{0, 1\}$ is binary).
- **Lean counterexamples (`Papers/arxiv_2407_13917/Counterexamples.lean`)**:
  - `Papers.arxiv_2407_13917.theorem32_and_corollary35_counterexample`: on the strictly positive feasible instance $(\mathbf{S}, \mathbf{U}, \mathbf{V}, \mathbf{Z}) = (\mathrm{ceS}, \mathrm{ceU}, \mathrm{ceV}, \mathrm{ceZ})$ above, cross-ratio invariance (`multiSinkhornSeq_crossRatio`) forces every iterate $t \in \mathbb{N}$ to satisfy the uniform lower bounds
    $$L_1(\mathbf{\Gamma}^{(t)}) \ge \frac{1}{2}, \quad L_1(\mathbf{\Gamma}^{\prime(t)}) \ge \frac{1}{12}, \quad D_{\mathrm{KL}}(\pi_{\mathbf{v}_\eta} \,\|\, \pi_{\mathbf{v}_\eta^{(t)}}) \ge \frac{1}{72}, \quad D_{\mathrm{KL}}(\pi_{\mathbf{u}_\eta} \,\|\, \pi_{\mathbf{u}_\eta^{(t)}}) \ge \frac{1}{2592}.$$
  - `Papers.arxiv_2407_13917.binaryU_nonconvergence_counterexample`: on the binary-weight feasible instance
    $$\mathbf{S} = \begin{bmatrix} 1 & 1 \\ 1 & 1 \end{bmatrix}, \quad \mathbf{u}_1 = \begin{bmatrix} 1 \\ 0 \end{bmatrix}, \quad \mathbf{v}_1 = \begin{bmatrix} 3/4 \\ 1/4 \end{bmatrix}, \quad \mathbf{u}_2 = \begin{bmatrix} 0 \\ 1 \end{bmatrix}, \quad \mathbf{v}_2 = \begin{bmatrix} 1/4 \\ 3/4 \end{bmatrix}, \quad \mathbf{Z} = \begin{bmatrix} 3/4 & 1/4 \\ 1/4 & 3/4 \end{bmatrix},$$
    the iterates alternate in an exact period-2 cycle for all $t \ge 1$ with
    $$L_1(\mathbf{\Gamma}^{(t)}) = 1 \quad \text{and} \quad D_{\mathrm{KL}}(\pi_{\mathbf{v}_\eta} \,\|\, \pi_{\mathbf{v}_\eta^{(t)}}) = \frac{1}{2}\log 3 > 0.$$
- **Amended formalization (`Papers/arxiv_2407_13917/ConvergenceRates.lean`)**:
  - `singleSinkhorn_kl_convergence` and `singleSinkhorn_L1_convergence` prove the exact KL and $L_1$ iteration bounds for single-set Sinkhorn ($k = 1$) with nonnegative score matrix $\mathbf{S} \ge 0$ under Chakrabarty & Khanna's support-feasibility condition ($\mathrm{supp}(\mathbf{Z}) \subseteq \mathrm{supp}(\mathbf{S})$), while `singleSinkhorn_kl_convergence_of_pos`, `singleSinkhorn_L1_convergence_of_pos`, and `singleSinkhorn_entropic_L1_convergence` establish the strictly positive and entropic cases assuming only marginal mass balance $\sum_i v_i = \sum_j u_j$.
  - `multiSinkhorn_kl_convergence_of_scaled`, `multiSinkhorn_L1_convergence_of_scaled`, and `multiSinkhorn_entropic_L1_convergence_of_scaled` prove the multi-set KL, $L_1$, and entropic $L_1$ convergence rates for arbitrary $k \ge 1$ under the additional structural hypothesis that all marginal pairs $(\mathbf{u}_\eta, \mathbf{v}_\eta)$ are positive scalar multiples of a common pair $(\mathbf{u}_0, \mathbf{v}_0)$, where the switching terms vanish identically.

---

### 3. Diagonal Rank-1 Factorization Claim for Binary Column Weights with $k \ge 2$

- **Source location (`arXiv:2407.13917v1`)**: Appendix C, Section C.1 (lines 859–860).
- **Note**: Section C.1 states that when all $u_{\eta, j}$ are binary ($u_{\eta, j} \in \{0, c\}$), any feasible solution $\mathbf{\Gamma}$ of Eqs. (35a)–(35c) has the form $\mathbf{\Gamma} = \left(\prod_{\eta=1}^k \mathrm{diag}(\mathbf{a}_\eta)\right) \mathbf{S} \, \mathrm{diag}(\mathbf{b}) = \mathrm{diag}(\mathbf{a})\mathbf{S}\mathrm{diag}(\mathbf{b})$. While the KKT stationarity conditions (Eqs. 37a–37c) yield a product of per-constraint row scalings and column scalings, the row scaling $\exp(-\frac{1}{\tau}\sum_{\eta=1}^k \theta_{\eta, v, i} u_{\eta, j})$ depends on $j$ whenever $u_{\eta, j}$ varies with $j$, and therefore does not collapse to a single left diagonal matrix $\mathrm{diag}(\mathbf{a})$ independent of $j$ when $k \ge 2$. Any matrix of the form $\mathrm{diag}(\mathbf{a})\mathbf{S}\mathrm{diag}(\mathbf{b})$ preserves the cross-ratios of $\mathbf{S}$, whereas multi-set binary marginal constraints can uniquely determine a matrix with a different cross-ratio.
- **Lean counterexample (`Papers/arxiv_2407_13917/Counterexamples.lean`)**:
  - `Papers.arxiv_2407_13917.appendixC_rankOne_factorization_counterexample`: on the binary-weight instance $(\mathrm{binS}, \mathrm{binU}, \mathrm{binV})$ above (with $u_{\eta, j} \in \{0, 1\}$ and $\mathrm{binS}$ all-ones), `binZ_unique` proves that $\mathbf{Z} = \begin{bmatrix} 3/4 & 1/4 \\ 1/4 & 3/4 \end{bmatrix}$ is the unique feasible matrix in $[0, 1]^{2 \times 2}$, yet for every $\mathbf{a}, \mathbf{b} \in \mathbb{R}^2$, $\mathbf{Z} \neq \mathrm{diag}(\mathbf{a})\,\mathrm{binS}\,\mathrm{diag}(\mathbf{b})$ because $Z_{0,0} Z_{1,1} = 9/16 \neq 1/16 = Z_{0,1} Z_{1,0}$.
- **Positive formalization (`Papers/arxiv_2407_13917/LinSATLayer.lean`)**:
  - `entropicLagrangian_grad_eq_zero_iff` formalizes the exact entrywise KKT stationarity condition (Eq. 37c), and `entropicKKT_diagonal_of_const_col` proves that the rank-1 diagonal factorization $\Gamma_{i,j} = a_i S_{i,j} b_j$ holds when $u_{\eta, j}$ takes a constant nonzero value $c > 0$ across all $(\eta, j)$.

## Source & Attribution

- **Title**: *LinSATNet: The Positive Linear Satisfiability Neural Networks*
- **Author(s)**: Runzhong Wang, Yunhao Zhang, Ziao Guo, Tianyi Chen, Xiaokang Yang, Junchi Yan
- **Copyright**: Copyright © 2024 Runzhong Wang, Yunhao Zhang, Ziao Guo, Tianyi Chen, Xiaokang Yang, Junchi Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.13917 (`arXiv:2407.13917v1`); DOI: https://doi.org/10.5555/3618408.3619931; arXiv cs.AI (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 (`v4.36.0`) formalization of the mathematical theory of **LinSATNet** from `example_paper.tex` (`arXiv:2407.13917v1`), developed inside `namespace Papers.arxiv_2407_13917`. All definitions and proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`s.

- **Included in scope**:
  - Single-set and multi-set Sinkhorn matrix normalization algorithms (Algorithms 1–3), marginal $L_1$ errors, normalized vector and matrix Kullback–Leibler (KL) divergences, column-support/score-ratio parameters $(\Delta, \alpha)$, cross-ratio and column-sum invariants, and transport-matrix equivalence with Cuturi's formulation (Section 3.1, Section 3.2, Appendix A).
  - Positive linear constraint systems $\mathbf{A}\mathbf{x} \le \mathbf{b}$, $\mathbf{C}\mathbf{x} \ge \mathbf{d}$, $\mathbf{E}\mathbf{x} = \mathbf{f}$ on $\mathbf{x} \in [0, 1]^l$, encoding of unconstrained scores $\mathbf{W} \mapsto \mathbf{S} = \exp(\mathbf{W}/\tau)$, single-constraint packing/covering/equality marginal reductions, multi-constraint stacking with dedicated per-constraint dummy columns, four-variable feasible/infeasible benchmark examples, and entropic regularization KKT stationarity analysis (Section 1, Section 3.3, Appendix C.1, Appendix D).
  - KL-divergence and $L_1$ marginal-error convergence rates via Sason's upper bound and Pinsker's inequality, including single-set convergence (Theorem 3.1 and entropic Eq. 38), exact multi-set step-difference and telescoping identities with index-switching terms, and multi-set convergence for scale-invariant marginal families (Section 3.2, Appendix B, Appendix C.3).
  - Constrained decision and optimization case studies—Traveling Salesman Problem with starting/ending and priority constraints (TSP-SE and TSP-PRI), Partial Graph Matching with outliers on both sides, and Predictive Portfolio Allocation with Sharpe ratio and S&P 500 tech-giant preference constraints—together with explicit reductions to `PosLinearSystem` and multi-set Sinkhorn marginal plans (Sections 4–6).
  - Explicit `2 × 2` feasible counterexamples establishing exact mathematical boundaries for three multi-set statements when $k \ge 2$ (Section 3.2, Appendix B, Appendix C.1).
- **Outside scope**:
  - Empirical neural-network training/inference experiments and timing benchmarks (Tables 1–7, Figures 1–3) and discrete post-processing heuristics (beam search in Section 4.3 and Hungarian top-$\phi$ rounding in Section 5.3).

## Module Structure & Source Correspondence

| Lean Module | Source Location (`example_paper.tex`, `arXiv:2407.13917v1`) | Key Formalized Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2407_13917.lean` | Umbrella re-export | Re-exports all seven submodules below |
| `Papers/arxiv_2407_13917/Defs.lean` | Sec. 3.1 Eqs. (2)–(4b), Alg. 1; Sec. 3.2 Eqs. (5)–(9), (11a)–(11b), Alg. 2; App. A Eqs. (22)–(23) | `initPlan`, `singleSinkhornSeq`, `multiSinkhornSeq`, `IsBalancedMarginals`, `IsFeasiblePlan`, `vecKLDiv`, `matrixKLDiv`, `maxColSupport`, `scoreRatio`, `cuturiSeq_eq_mul_singleSinkhornSeq`, `multiSinkhornSeq_crossRatio` |
| `Papers/arxiv_2407_13917/LinSATLayer.lean` | Sec. 1 Eq. (1); Sec. 3.3 Eqs. (13)–(17); App. C.1 Eqs. (35a)–(37c); App. D Eqs. (39)–(42) | `PosLinearSystem`, `IsPosLinearFeasible`, `encodeScoreMatrix`, `packing_iff_exists_dummy`, `covering_iff_exists_dummy`, `equality_iff_exists_dummy`, `isPosLinearFeasible_iff_exists_marginalMatrix`, `appendixD_feasible_plan`, `appendixD_infeasible`, `entropicLagrangian_grad_eq_zero_iff` |
| `Papers/arxiv_2407_13917/CaseStudies.lean` | Sec. 4.2 Eqs. (18)–(19); Sec. 5.2 Eqs. (20a)–(20c); Sec. 6.2 & 6.4 Eq. (21) | `IsTSPSEMatrix`, `IsTSPPRIMatrix`, `binaryTSPSE_iff_exists_perm`, `binaryTSPPRI_iff_exists_perm`, `IsPartialGMMatrix`, `binaryPartialGM_iff_partialBijection`, `sharpeRatio`, `IsPortfolioFeasible`, `exists_portfolioFeasible_sp500_benchmark` |
| `Papers/arxiv_2407_13917/Convergence.lean` | Sec. 3.2 Lem. 3.3–3.4, Cor. 3.5; App. B Eqs. (24)–(34) | `matrixKLDiv_initPlan_le`, `marginalL1Error_sq_le_two_mul_vecKLDiv`, `matrixKLDiv_sub_halfSeq`, `matrixKLDiv_halfSeq_sub_succ`, `matrixKLDiv_telescoping_with_switch`, `matrixKLDiv_telescoping_of_const_U` |
| `Papers/arxiv_2407_13917/ConvergenceRates.lean` | Sec. 3.1 Thm. 3.1; Sec. 3.2 Thm. 3.2, Cor. 3.5; App. C.3 Eq. (38) | `singleSinkhorn_kl_convergence`, `singleSinkhorn_L1_convergence`, `singleSinkhorn_L1_convergence_of_pos`, `multiSinkhorn_kl_convergence_of_scaled`, `multiSinkhorn_L1_convergence_of_scaled`, `singleSinkhorn_entropic_L1_convergence`, `multiSinkhorn_entropic_L1_convergence_of_scaled` |
| `Papers/arxiv_2407_13917/Applications.lean` | Sec. 3.2–3.3 & Sec. 4.2, 5.2, 6.2, 6.4 | `flattenMatrix`, `unflattenVec`, `isPosLinearFeasible_iff_exists_feasiblePlan`, `tspSESystem`, `tspPRISystem`, `partialGMSystem`, `portfolioSystem`, `exists_marginalMatrix_sp500_benchmark` |
| `Papers/arxiv_2407_13917/Counterexamples.lean` | Sec. 3.2 Lem. 3.4, Thm. 3.2, Cor. 3.5; App. B Eq. (32); App. C.1 & C.3 Eq. (38) | `lemma34_col_step_counterexample`, `theorem32_and_corollary35_counterexample`, `appendixC_rankOne_factorization_counterexample`, `binaryU_nonconvergence_counterexample` |
