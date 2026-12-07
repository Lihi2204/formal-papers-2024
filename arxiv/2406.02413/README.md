# Variance-Reduced Fast Krasnoselskii–Mann Methods for Finite-Sum Root-Finding Problems (`arXiv:2406.02413v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Quoc Tran-Dinh, *"Variance-Reduced Fast Krasnoselskii-Mann Methods for Finite-Sum Root-Finding Problems"* (`arXiv:2406.02413v4`, compiled source `AVFR4NE_MOR2025_R2.tex`).

## Formalization Notes

All citations below refer to the compiled LaTeX source of Quoc Tran-Dinh, *"Variance-Reduced Fast Krasnoselskii-Mann Methods for Finite-Sum Root-Finding Problems"* (`arXiv:2406.02413v4`, `AVFR4NE_MOR2025_R2.tex`). Each discrepancy or convention choice below was identified while checking every theorem statement and proof step in Lean 4, and substantive discrepancies are accompanied by compiling counterexamples on genuine Hilbert and probability carriers satisfying all stated assumptions.

### 1. Two-Batch SAGA Update and Regression Witness (`Lemma 2.2`)

- **Source status (`v4` vs earlier `v1` draft)**: In `arXiv:2406.02413v4` (Subsection 2.2, `Lemma 2.2`), the SAGA estimator $\widetilde{S}^k$ refreshes the component table $\widehat{G}_i^k$ using an independent $b$-element without-replacement mini-batch $\widehat{\mathcal{B}}_k$ and evaluates the stochastic step using an independent i.i.d. with-replacement mini-batch $\mathcal{B}_k$. The earlier `v1` preprint draft used the same mini-batch $\mathcal{B}_k$ for both refreshing $\widehat{G}_i^k$ and evaluating $\widehat{G}_{\mathcal{B}_k}^k$.
- **Why two batches are required**: Whenever $i \in \mathcal{B}_k$ at $k \ge 1$ under same-batch updates, $\widehat{G}_i^k = G_i x^{k-1}$ so $\widehat{G}_{\mathcal{B}_k}^k = G_{\mathcal{B}_k} x^{k-1}$ identically, collapsing the $(1 - \gamma_k)\widehat{G}_{\mathcal{B}_k}^k$ term with $-\gamma_k G_{\mathcal{B}_k} x^{k-1}$ into $-G_{\mathcal{B}_k} x^{k-1}$ (`sagaSTilde_sameBatch_eq` in [`Errata.lean`](Papers/arxiv_2406_02413/Errata.lean)) and violating conditional unbiasedness unless the refreshed average table already matches $Gx^{k-1}$.
- **Formalized regression witness**: `exists_sameBatch_saga_unbiased_failure` ([`Errata.lean`](Papers/arxiv_2406_02413/Errata.lean)) constructs an $n = 2$, $b = 1$ instance on `ℝ` with `Bool × Bool` coin flips and $G_0(u) = u$, $G_1(u) = 0$ where same-batch SAGA fails conditional unbiasedness strictly at $k = 2$.
- **Formalized statement**: `IsTwoBatchSAGA` ([`Estimators.lean`](Papers/arxiv_2406_02413/Estimators.lean)) formalizes the two-batch SAGA rule of `v4`, proving `le_SAGA_estimator_eqs` and `isVarianceReducedEstimator_saga` for `Lemma 2.2`.

### 2. Upper Mini-Batch Bound in `Corollary 3.2`

- **Source status (`v4` vs earlier `v1` draft)**: `arXiv:2406.02413v4` (`Corollary 3.2`) assumes $1 \le b \le \min\{n, 4 n^{2/3}\}$ and sets $\beta := \frac{b^3}{2L(b^3 + 64n^2)}$, concluding $\beta \in \big[\frac{1}{2L(1 + 64n^2)}, \frac{1}{4L}\big]$. (The earlier `v1` preprint draft printed $16 n^{2/3}$ in place of $4 n^{2/3}$.)
- **Why $b \le 4 n^{2/3}$ is tight**: Comparing $\beta = \frac{b^3}{2L(b^3 + 64n^2)}$ against $\frac{1}{4L}$ is equivalent to $b^3 \le 64n^2$, i.e., $b \le 4n^{2/3}$. For $4n^{2/3} < b \le \min\{n, 16n^{2/3}\}$, one obtains $\beta > \frac{1}{4L}$.
- **Formalized regression witness**: `saga_complexity_beta_gt_inv_four_L` ([`Errata.lean`](Papers/arxiv_2406_02413/Errata.lean)) proves that for every $L > 0$, $(n, b) = (125, 101)$ satisfies $1 \le b < n$, $b \le \min\{n, 16 n^{2/3}\}$, and $0 < \beta < \mathrm{betaBarSublinear}$ (where `betaBarSublinear` is the un-capped `v1` expression $\frac{\rho}{[\rho + (r+1)(\Theta + \hat{\Theta})]L}$, rather than `v4`'s $\min$-capped $\bar{\beta} \le \frac{1}{4L}$), while $\beta > \frac{1}{4L}$.
- **Formalized statement**: `co_SAGA_complexity` and `co_SAGA_oracle_complexity` ([`Complexity.lean`](Papers/arxiv_2406_02413/Complexity.lean)) formalize `Corollary 3.2` under $b^3 \le 64n^2$ ($b \le 4n^{2/3}$), including the optimal $b = \lceil n^{2/3} \rceil \le 2n^{2/3}$ oracle choice for all $n \ge 1$.

### 3. Initial Variance Hypothesis and Stepsize Match in Linear Convergence (`Theorem 4.1`)

- **Source location**: `arXiv:2406.02413v4`, `Theorem 4.1` (Section 4) and its proof.
- **Discrepancies**:
  1. **Omitted initial variance assumption $\Delta_0 = 0$ a.s.**: Unlike `Theorem 3.1`, `Theorem 4.1` does not state $\Delta_0 = 0$ almost surely. When $\Delta_0 > 0$, $\mathcal{E}_0$ contains a positive $\Delta_0$ term and the bound $\mathcal{E}_0 \le 4(1 + 2L^2\beta^2)\|x^0 - x^\star\|^2$ can fail, propagating into $\mathbb{E}[\|x^k - x^\star\|^2]$ for $k \ge 2$.
  2. **Stepsize substitution**: The proof of `Theorem 4.1` states that choosing $r = 1$ and $s = 3$ in `Lemma 10.1` (Appendix D) yields the fixed-parameter update of `Theorem 4.1`. However, `Lemma 10.1` yields $\eta = \frac{2\beta(s-1)}{s} = \frac{4}{3}\beta$, whereas `Theorem 4.1` sets $\eta = \beta$.
- **Formalized counterexample**: `exists_avfr4sne_without_delta_zero_counterexample` ([`Errata.lean`](Papers/arxiv_2406_02413/Errata.lean)) constructs a 1D problem on $\mathbb{R}$ ($G_0(u) = u$, $L = \sigma = 1$, $x^\star = x^0 = 0$) satisfying all stated hypotheses of `Theorem 4.1` (including strict $\beta \in (0, \bar{\beta})$) except $\Delta_0 = 0$ (with $\Delta_0 \equiv 2$), where $\mathbb{E}[\|x^2 - x^\star\|^2] = \beta^2 > 0$ violates the claimed bound.
- **Formalized statement**: `th_AVFR4SNE_convergence` ([`LinearRate.lean`](Papers/arxiv_2406_02413/LinearRate.lean)) includes the explicit hypothesis `delta 0 =ᵐ[μ] 0`, retains the verbatim stepsize $\eta_k = \beta$ from `Theorem 4.1`, and strictly strengthens its open stepsize range $(0, \bar{\beta})$ to $(0, \bar{\beta}]$ (matching the proof's $\beta \le \bar{\beta}$), proving the exact linear MSE rate and iteration complexity directly via the shifted Lyapunov functional `ecLinLyap`.

### 4. Lower Interval Threshold in BFS Cocoercivity (`Lemma 5.1(c)`)

- **Source status (`v4` vs earlier `v1` draft)**: `arXiv:2406.02413v4` (`Lemma 5.1(c)`) assumes $\frac{2(1 - \sqrt{1 - L_g\nu})}{L_g} < \lambda < \frac{2(1 + \sqrt{1 - L_g\nu})}{L_g}$ and concludes that $\mathcal{G}_{i,\lambda}$ is $\frac{1}{L}$-cocoercive with $L := \frac{4(1 - L_g\nu)}{\lambda(4 - L_g\lambda) - 4\nu} > 0$. (The earlier `v1` preprint draft printed $\nu < \lambda$ as the lower bound, whereas $\frac{2(1 - \sqrt{1 - L_g\nu})}{L_g} = \frac{2\nu}{1 + \sqrt{1 - L_g\nu}} > \nu$ for $\nu > 0$.)
- **Formalized tightness witness**: `exists_bfsSummand_not_monotone_below_threshold` ([`InclusionBFS.lean`](Papers/arxiv_2406_02413/InclusionBFS.lean)) gives an explicit planar witness on `EuclideanSpace ℝ (Fin 2)` ($L_g = 1/2$, $\nu = 1$, $\lambda = 21/20$) satisfying `HasInclusionAssumptions` and $\nu < \lambda < \frac{2(1 - \sqrt{1 - L_g\nu})}{L_g}$ where $\langle \mathcal{G}_{0,\lambda}(x_0) - \mathcal{G}_{0,\lambda}(0), x_0 \rangle = -25/202 < 0$, showing monotonicity and $\beta$-cocoercivity fail below the lower root for every $\beta \ge 0$.
- **Formalized statement**: `le_BFS_oper_properties_c` ([`InclusionBFS.lean`](Papers/arxiv_2406_02413/InclusionBFS.lean)) proves $L > 0$ and $\frac{1}{L}$-cocoercivity on the exact root interval $\frac{2(1 - \sqrt{1 - L_g\nu})}{L_g} < \lambda < \frac{2(1 + \sqrt{1 - L_g\nu})}{L_g}$. Moreover, for $2\nu \le \lambda < \frac{2(1 + \sqrt{1 - L_g\nu})}{L_g}$ (as assumed in `Theorem 5.1`), the lower root bound holds automatically via `MonotoneOperator.two_mul_one_sub_sqrt_div_lt_of_two_mul_le` (`le_BFS_oper_properties_c_of_two_mul_le`).

### 5. Abstract Estimator Transfer in `(VRKM4NI)` (`Theorem 5.1`)

- **Source location**: `arXiv:2406.02413v4`, Algorithm `(VRKM4NI)` (Subsection 5.1), invoked in the proof of `Theorem 5.1`.
  Subsection 5.1 states that if $\widetilde{S}_u^k$ satisfies `Definition 2.1` for $S_u^k = Gu^k - \gamma_k Gu^{k-1}$ with $u^k = J_{\lambda T}x^k$, then $\widetilde{\mathcal{S}}_\lambda^k := \widetilde{S}_u^k + \lambda^{-1}(x^k - u^k) - \frac{\gamma_k}{\lambda}(x^{k-1} - u^{k-1})$ also satisfies `Definition 2.1` for $\mathcal{S}_\lambda^k = \mathcal{G}_\lambda x^k - \gamma_k \mathcal{G}_\lambda x^{k-1}$.
- **Note**: While conditional unbiasedness and $\mathbb{E}_k[\|\widetilde{\mathcal{S}}_\lambda^k - \mathcal{S}_\lambda^k\|^2] = \mathbb{E}_k[\|\widetilde{S}_u^k - S_u^k\|^2]$ follow immediately from `bfsTransferredEstimator_sub_exactSOp_eq` ([`InclusionBFS.lean`](Papers/arxiv_2406_02413/InclusionBFS.lean)), the third condition of `Definition 2.1` couples $\Delta_k$ to the averaged squared change $U_k$: for $u$, the error recursion involves $U_k^u = \frac{1}{n}\sum_i \|G_i u^k - G_i u^{k-1}\|^2$, whereas for $\mathcal{G}_\lambda$ it requires $U_k^x = \frac{1}{n}\sum_i \|\mathcal{G}_{i,\lambda} x^k - \mathcal{G}_{i,\lambda} x^{k-1}\|^2$. Because $J_{\lambda T}$ is nonexpansive rather than an isometry (or inversely coupled to $G_i$), $U_k^u$ is not bounded above by $U_k^x$ with the same $(\rho, \Theta, \hat{\Theta})$ in general.
- **Formalized counterexample**: `exists_bfs_abstract_vr_transfer_failure` ([`Errata.lean`](Papers/arxiv_2406_02413/Errata.lean)) exhibits a 2D Backward–Forward Splitting instance on `EuclideanSpace ℝ (Fin 2)` ($L_g = 1$, $\nu = 0$, $\lambda = 1$, $L_{\mathrm{BFS}} = 4/3$) where $\widetilde{S}_u^k$ satisfies `IsVarianceReducedEstimator` for $(G, u)$ with $(\rho, \Theta, \hat{\Theta}) = (1/2, 1/32, 0)$ (so $\rho \in (0, 1)$), $\Delta_0^u = 0$, and $0 < \beta < \min\{\mathrm{betaBarSublinear},\, \frac{1}{(r+1)L_{\mathrm{BFS}}}\}$, yet no sequence $\Delta_k^{\mathrm{BFS}}$ with $\Delta_0^{\mathrm{BFS}} = 0$ a.s. satisfies `IsVarianceReducedEstimator` for $(\mathcal{G}_\lambda, x)$ with the same parameters $(\rho, \Theta, \hat{\Theta})$.
- **Amended formalizations**: [`InclusionBFS.lean`](Papers/arxiv_2406_02413/InclusionBFS.lean) proves `Theorem 5.1` in two complementary forms:
  1. General BFS convergence theorems (`th_AVFR4NI_convergence_expectation`, `th_AVFR4NI_convergence_ae`) when the BFS sequence is driven by an `IsVarianceReducedEstimator` for the BFS summands $\mathcal{G}_{i,\lambda}$ (covering both loopless-SVRG and two-batch SAGA).
  2. An unconditional bridge (`bfsTransferredEstimator_svrg_eq`, `isVarianceReducedEstimator_bfs_svrg`, `th_AVFR4NI_svrg_convergence`) proving that for the concrete loopless-SVRG estimator (`svrgSTilde`), the $\lambda^{-1}(w^k - u_w^k)$ offsets cancel identically over every mini-batch `Fin b → Fin n` ($b \ge 1$) so `(VRKM4NI)` on $(G, u)$ coincides pointwise with `(VFKM)` on $(\mathcal{G}_\lambda, x)$ and inherits all expectation and almost-sure rates with zero extra assumptions.

### 6. Un-capped Sublinear Stepsize Threshold (`betaBarSublinear`) and `Corollary 3.2` Boundary

- **Source vs Lean definition**: In `arXiv:2406.02413v4` (`eq:AVFR4NE_constants`), the sublinear stepsize cap is $\bar{\beta} := \min\left\{\frac{\rho}{[\rho + (r+1)(\Theta + \hat{\Theta})]L},\, \frac{1}{(r+1)L}\right\}$. In [`KeyEstimate.lean`](Papers/arxiv_2406_02413/KeyEstimate.lean), `betaBarSublinear` uses the un-capped threshold $\frac{\rho}{[\rho + (r+1)(\Theta + \hat{\Theta})]L}$ (omitting $\frac{1}{(r+1)L}$).
- **Strengthening effect and `Lemma 9.5` (`le:AVFR4NE_auxiliary_lemma2`)**: In `arXiv:2406.02413v4`, the proof of `Lemma 9.5` checks $\frac{2\theta_k}{L} - \eta_k > 0$ via $(r+1)L\beta < 1$, which follows from `v4`'s $\min$-capped $\bar{\beta}$ (though not from the un-capped `betaBarSublinear` when $\Theta + \hat{\Theta}$ is small). Because `le_AVFR4NE_auxiliary_lemma2` ([`SublinearRate.lean`](Papers/arxiv_2406_02413/SublinearRate.lean)) proves the $Z_k$ descent inequality unconditionally for all $0 < \beta \le L^{-1}$, omitting the $\frac{1}{(r+1)L}$ cap strictly strengthens `th_AVFR4NE_convergence`, `th_AVFR4NE_as_convergence`, and `th_AVFR4NI_convergence_*` relative to `v4`'s $\min\left\{\cdot, \frac{1}{(r+1)L}\right\}$.
- **Interaction with `Corollary 3.2` (`co:SAGA_complexity`)**: At the upper batch-size boundary $b = 4 n^{2/3}$ (for example, $n = 64$, $b = 64$, $L = 1$), $\beta = \frac{b^3}{2L(b^3 + 64n^2)} = \frac{1}{4L} = \frac{1}{(3+1)L}$ attains the $\frac{1}{(r+1)L}$ branch with equality, violating strict $\beta < \min\left\{\cdot, \frac{1}{(r+1)L}\right\}$ in `v4` while strictly satisfying Lean's un-capped `betaBarSublinear` and enabling `co_SAGA_complexity` at $b^3 = 64n^2$.

## Source & Attribution

- **Title**: *Variance-Reduced Fast Krasnoselkii-Mann Methods for Finite-Sum Root-Finding Problems*
- **Author(s)**: Quoc Tran-Dinh
- **Copyright**: Copyright © 2026 Quoc Tran-Dinh (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2406.02413> (`arXiv:2406.02413v4`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. Statement discrepancies discovered during formalization are documented with counterexamples and repaired formulations in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Generality**: Results are formulated universe-polymorphically over arbitrary real Hilbert spaces `[NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]` and probability spaces `(Ω, mΩ, μ)` with filtrations `ℱ : Filtration ℕ mΩ`, adding `[ProperSpace E] [MeasurableSpace E] [BorelSpace E]` for almost-sure iterate convergence in `th_AVFR4NE_as_convergence` and `th_AVFR4NI_convergence_ae` (`EuclideanSpace ℝ (Fin p)` in the paper's finite-dimensional setting satisfies `[ProperSpace]` automatically).
- **Coverage**: Formalizes every analytical and probabilistic definition, assumption, lemma, proposition, theorem, and corollary in Sections 1–5 and Appendices A–D of `AVFR4NE_MOR2025_R2.tex`, together with a concrete 2D planar finite-sum minimax saddle-point operator (`minimaxSaddleG`) and maximally co-hypomonotone inclusion (`cohypoNegEightT`) in [`Witnesses.lean`](Papers/arxiv_2406_02413/Witnesses.lean) illustrating the minimax optimization model of Subsection 6.1 (Subsection 6.2 reports Python numerical experiments). Statement discrepancies and regression witnesses are documented in `## Formalization Notes`, with compiling counterexamples in [`Errata.lean`](Papers/arxiv_2406_02413/Errata.lean) and [`InclusionBFS.lean`](Papers/arxiv_2406_02413/InclusionBFS.lean) and repaired formalizations verified alongside non-degenerate witnesses in [`Witnesses.lean`](Papers/arxiv_2406_02413/Witnesses.lean).

## Module Map

| Source Section / Item | Lean Module | Key Declarations (`Papers.arxiv_2406_02413`) |
| --- | --- | --- |
| Sec. 1.1–1.2, Sec. 2 ((CE), Asm. 1.1, (VFKM), Def. 2.1, Asm. 4.1) | [`Defs.lean`](Papers/arxiv_2406_02413/Defs.lean) | `finiteSumOp`, `IsAveragedCocoercive`, `IsStronglyQuasiMonotoneAt`, `xPrev`, `exactSOp`, `stepDiffAvgSq`, `IsVFKM`, `IsVarianceReducedEstimator` |
| Sec. 2.1–2.2 & App. B (Lem. 2.1, Lem. 2.2) | [`Estimators.lean`](Papers/arxiv_2406_02413/Estimators.lean) | `svrgRef`, `svrgSTilde`, `svrgDelta`, `IsLooplessSVRG`, `le_SVRG_estimator_eqs`, `isVarianceReducedEstimator_svrg`, `sagaTable`, `sagaSTilde`, `sagaDelta`, `IsTwoBatchSAGA`, `le_SAGA_estimator_eqs`, `isVarianceReducedEstimator_saga` |
| Sec. 3.1 & App. C.1 (Lem. 3.1, Lem. 9.1, Lem. 9.2) | [`KeyEstimate.lean`](Papers/arxiv_2406_02413/KeyEstimate.lean) | `betaBarSublinear`, `lambdaSublinear`, `psiSublinear`, `sublinearC0`–`sublinearC3`, `qkLyap`, `lkLyap`, `ecLyap`, `le_bound_Qk`, `le_bound_Lk`, `le_AVFR4NE_key_estimate`, `ecLyap_ae_descent` |
| Sec. 3.2 & App. C.2 (Lem. 9.3–9.5, Thm. 3.1) | [`SublinearRate.lean`](Papers/arxiv_2406_02413/SublinearRate.lean) | `le_lower_bounding_Ec_0`, `wkLyap`, `le_AVFR4NE_key_bound_of_Wk`, `zkLyap`, `le_AVFR4NE_auxiliary_lemma2`, `th_AVFR4NE_convergence` |
| Sec. 3.3 (Thm. 3.2) | [`AlmostSure.lean`](Papers/arxiv_2406_02413/AlmostSure.lean) | `ae_ecLyap_tendsto_and_summable`, `ae_weighted_delta_summable_and_tendsto_zero`, `ae_sublinear_rates`, `ae_norm_sub_zeroSet_sq_tendsto`, `th_AVFR4NE_as_convergence` |
| Sec. 3.4, Sec. 4.2 & App. C.3 (Cor. 3.1, Cor. 3.2, Cor. 4.1) | [`Complexity.lean`](Papers/arxiv_2406_02413/Complexity.lean) | `svrgSublinearBeta`, `svrgExpectedOracleEval`, `co_SVRG_complexity`, `co_SVRG_oracle_complexity`, `sagaSublinearBeta`, `sagaOracleEval`, `co_SAGA_complexity`, `co_SAGA_oracle_complexity`, `linDisc_nonneg`, `inv_omegaLinConst_at_betaBarLinear_le`, `co_complexity_for_AVFR4SNE_svrg`, `co_complexity_for_AVFR4SNE_saga`, `co_complexity_for_AVFR4SNE` |
| Sec. 4 & App. D (Asm. 4.1, Thm. 4.1, Rem. 4.1, Lem. 10.1) | [`LinearRate.lean`](Papers/arxiv_2406_02413/LinearRate.lean) | `kappaConst`, `gammaLinConst`, `mLinConst`, `nLinConst`, `betaBarLinear`, `omegaLinConst`, `ecGenLinLyap`, `le_AVFR4SNE_key_estimate`, `ecLinLyap`, `th_AVFR4SNE_convergence`, `single_component_condition_number_convergence` |
| Sec. 5 & App. A.2 (Asm. 5.1, Lem. 5.1, (VRKM4NI), Thm. 5.1) | [`InclusionBFS.lean`](Papers/arxiv_2406_02413/InclusionBFS.lean) | `HasInclusionAssumptions`, `bfsSummand`, `bfsFiniteSumOp`, `bfsLipschitzConst`, `fbsResidualOp`, `le_BFS_oper_properties_a`, `le_BFS_oper_properties_b`, `le_BFS_oper_properties_c`, `IsVRKM4NI`, `bfsTransferredEstimator_svrg_eq`, `isVarianceReducedEstimator_bfs_svrg`, `th_AVFR4NI_convergence_expectation`, `th_AVFR4NI_convergence_ae`, `th_AVFR4NI_svrg_convergence` |
| Discrepancy and regression counterexamples | [`Errata.lean`](Papers/arxiv_2406_02413/Errata.lean) | `sagaSTilde_sameBatch_eq`, `exists_sameBatch_saga_unbiased_failure`, `saga_complexity_beta_gt_inv_four_L`, `exists_avfr4sne_without_delta_zero_counterexample`, `exists_bfs_abstract_vr_transfer_failure` |
| Sec. 1.1 & Sec. 6.1 non-vacuity and separation witnesses | [`Witnesses.lean`](Papers/arxiv_2406_02413/Witnesses.lean) | `averagedCocoercive_strictly_weaker_than_summand_cocoercive`, `cocoercive_finiteSumOp_not_isAveragedCocoercive`, `minimaxSaddleG`, `cohypoNegEightT`, `hasInclusionAssumptions_minimaxSaddle`, `isLooplessSVRG_prodCoin`, `isTwoBatchSAGA_prodCoin`, `witness_AVFR4NE_sublinear_svrg`, `witness_AVFR4NE_sublinear_saga`, `witness_AVFR4SNE_linear_svrg`, `witness_AVFR4NI_inclusion_svrg` |

## Reusable Upstream Libraries

Shared optimization and stochastic-approximation carriers reused across the formalization include:
- `PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive`: `IsCocoercive` and Lipschitz/monotonicity APIs.
- `PaperLib.Optimization.MonotoneEquation.HalfspaceProjection`: `MonotoneEquation.zeroSet` and `mem_zeroSet_iff`.
- `PaperLib.Optimization.MonotoneEquation.ChambolleDossal`: `quasi_fejer_additive_bounds`, `tendsto_quadratic_mul_zero_of_summable_linear_mul`, and `ae_tendsto_zeroSet_of_ae_tendsto_dist_sq`.
- `PaperLib.Optimization.MonotoneOperator.{Cohypomonotone,CohypomonotoneResolvent}`: `IsMaximalCohypomonotone`, `resolvent`, `fbResidual`, `bfsOp`, `bfsCocoercivityConst`, and exact BFS cocoercivity/nonexpansiveness lemmas.
- `PaperLib.Probability.StochasticApproximation.{RobbinsSiegmund,VarianceReduction}`: `MeasureTheory.IsAlmostSupermartingale`, `ae_summable_and_exists_tendsto`, `ProbabilityTheory.miniBatchAvg`, and conditional variance bounds (paired with `sampleBatchAvg` in `Defs.lean` for i.i.d. with-replacement evaluation mini-batches).

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers
lake exe axioms --root Papers
```
