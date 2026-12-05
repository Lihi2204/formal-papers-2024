# An Efficient Sum-Rate Maximization Algorithm for Fluid Antenna-Assisted ISAC System (`arXiv:2405.06516v1`)

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, optimization formulations, closed-form updates and projections, coordinate gradient formulas, global quadratic minorization, and block descent properties from Qian Zhang, Mingjie Shao, Tong Zhang, Gaojie Chen, Ju Liu, and P. C. Ching (`arXiv:2405.06516v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *An Efficient Sum-Rate Maximization Algorithm for Fluid Antenna-Assisted ISAC System*
- **Author(s)**: Qian Zhang, Mingjie Shao, Tong Zhang, Gaojie Chen, Ju Liu, P. C. Ching
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: <https://arxiv.org/abs/2405.06516> (`arXiv:2405.06516v1`); arXiv cs.IT (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (<https://creativecommons.org/publicdomain/zero/1.0/>, legal code: <https://creativecommons.org/publicdomain/zero/1.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **WMMSE surrogate objective and matrix noise term (Eq. (6), `CL2024_FA.tex:182-184`)**:
   - **Printed statement**: The preprint writes
     $$\mathcal{F}(\mathbf{w}, \mathbf{t}, \mathbf{u}, \boldsymbol{\rho}) = \sum_{k=1}^K \left[\mathbf{w}_k^{\mathrm{H}} \mathbf{A}(\mathbf{t}) \mathbf{w}_k - 2\mathscr{R}\{\mathbf{b}_k^{\mathrm{H}}(\mathbf{t})\mathbf{w}_k\} - \log(\rho_k)\right]$$
     with $\mathbf{A}(\mathbf{t}) = \sum_{k=1}^K \rho_k |u_k|^2 \mathbf{h}_k(\mathbf{t})\mathbf{h}_k^{\mathrm{H}}(\mathbf{t}) + \sigma_k^2$ (adding scalar $\sigma_k^2$ to an $M \times M$ matrix and omitting the additive constant term $\sum_{k=1}^K \rho_k(1 + |u_k|^2\sigma_k^2)$ from the standard WMMSE expansion $\sum_{k=1}^K (\rho_k e_k - \log \rho_k)$).
   - **Counterexample**: Without the $\sum_{k=1}^K \rho_k(1 + |u_k|^2\sigma_k^2)$ term, minimizing $\mathcal{F}$ over $\boldsymbol{\rho} \in \mathbb{R}_{++}^K$ in Eq. (7b) is unbounded below as $\rho_k \to +\infty$ (for instance, at $\mathbf{w} = \mathbf{0}$, $\mathcal{F}_{\mathrm{printed}}(\mathbf{0}, \mathbf{t}, \mathbf{0}, \boldsymbol{\rho}) = -\sum_{k=1}^K \log \rho_k \to -\infty$), so the closed-form weight update $\rho_k^{\ell+1} = 1 + \gamma_k$ in the unnumbered display following Eqs. (7a)–(7d) (`CL2024_FA.tex:195-200`) does not minimize the literal printed objective. Formalized in `wmmseObjPrinted_counterexample` (`Papers/arxiv-2405.06516/ErrataVerification.lean`).
   - **Formalization**: `wmmseObj` defines the full weighted MSE objective $\sum_{k=1}^K (\rho_k e_k - \log \rho_k)$ and `wmmseMatrixA` defines $\mathbf{A}_0(\mathbf{t}) = \sum_{j=1}^K \rho_j |u_j|^2 \mathbf{h}_j \mathbf{h}_j^{\mathrm{H}}$, restoring exact agreement with Eqs. (7a)–(7d), the unnumbered closed-form $(u, \rho)$ updates (`CL2024_FA.tex:195-200`), Eq. (11), and sum-rate equivalence (`wmmseObj_opt_eq_sumRate` in `Papers/arxiv-2405.06516/WmmsePda.lean`).

2. **Imaginary-part derivative term in $\nabla_{\mathbf{t}} \mathcal{F}(\mathbf{t})$ (unnumbered gradient display, `CL2024_FA.tex:315-320`)**:
   - **Printed statement**: The preprint writes
     $$\nabla_{\mathbf{t}} \mathcal{F}(\mathbf{t}) = \sum_{k=1}^K \left\{ \rho_k |u_k|^2 \delta_k^2 \sum_{i=1}^K \frac{\partial f_{k,i}}{\partial \mathbf{t}} - 2\mathscr{R}\{\rho_k u_k^* \delta_k\}\frac{\partial h_{k,k}}{\partial \mathbf{t}} \right\}.$$
     Because $\mathbf{u} \in \mathbb{C}^K$ (`CL2024_FA.tex:184`), expanding $\mathscr{R}\{\mathbf{b}_k(\mathbf{t})^{\mathrm{H}}\mathbf{w}_k\} = \rho_k \mathscr{R}\{u_k^* \delta_k^* \mathbf{a}(\mathbf{t}, \theta_k)^{\mathrm{H}}\mathbf{w}_k\} = \rho_k \mathscr{R}\{u_k^* \delta_k^*\} h_{k,k}(\mathbf{t}) - \rho_k \mathscr{I}\{u_k^* \delta_k^*\} \tilde{h}_{k,k}(\mathbf{t})$ yields an additional term $+2\rho_k \mathscr{I}\{u_k^* \delta_k^*\} \frac{\partial \tilde{h}_{k,k}}{\partial \mathbf{t}}$, and for general $\delta_k \in \mathbb{C}$ the quadratic coefficient uses $|\delta_k|^2$ rather than $\delta_k^2$.
   - **Counterexample**: For $M = 2, K = 1$, $\lambda = 1$, $\theta_1 = 0$, real channel gain $\delta_1 = 1$, $\rho_1 = 1$, complex equalizer $u_1 = j \in \mathbb{C}$, $\mathbf{t} = \mathbf{0}$, and $\mathbf{w}_1 = [1, 0]^{\mathrm{T}}$, the true partial derivative $\frac{\partial \mathcal{F}_{\mathbf{t}}}{\partial t_1}(\mathbf{0})$ equals $4\pi$, whereas the printed formula evaluates to $0$. Formalized in `epgGradWmmsePrinted_counterexample` (`Papers/arxiv-2405.06516/ErrataVerification.lean`).
   - **Formalization**: `epgGradWmmse` includes the full complex-gain derivative (`hasDerivAt_wmmseQuadPart_coord`), and `epgGradWmmse_eq_of_im_eq_zero` (`Papers/arxiv-2405.06516/ApvMinorization.lean`) shows that it reduces directly to the printed expression whenever $\mathscr{I}\{u_k^* \delta_k^*\} = 0$.

3. **Beamformer index notation (`CL2024_FA.tex:145`)**: The prose writes $\mathbf{w} = [\mathbf{w}_1^{\mathrm{T}}, \dots, \mathbf{w}_M^{\mathrm{T}}]^{\mathrm{T}}$ with upper index $M$ instead of $K$; the formalization uses `Fin K`, consistent with Eqs. (5b), (11), (16), and (18).

4. **Non-orthogonality condition in Appendix A (`CL2024_FA.tex:244-248`, `496-507`)**: When $S(\boldsymbol{\xi}) = \sum_{k=1}^K |\mathbf{a}^{\mathrm{H}}\boldsymbol{\xi}_k|^2 = 0$, Eq. (18) (`CL2024_FA.tex:503-507`, matching the inline formula at `CL2024_FA.tex:248`) gives $\mu = 1/\|\mathbf{a}\|_2^2$, making $\mathbf{I} - \mu \mathbf{a}\mathbf{a}^{\mathrm{H}}$ in Eq. (17) (`CL2024_FA.tex:496-500`) singular; `projProbingRankOne_kkt` and `projProbingRankOne_isBestApprox` assume the generic non-orthogonal regime $S(\boldsymbol{\xi}) > 0$.

5. **Inertial sequence indexing (`CL2024_FA.tex:295`)**: The prose initializes $\alpha_1 = 0$ while evaluating $\zeta_{i+1} = (\alpha_{i+1} - 1)/\alpha_{i+1}$; `epgAlpha` indexes from $\alpha_0 = 0$ (`epgAlpha 0 = 0`, `epgAlpha 1 = 1`, `epgZeta 0 = 0`) so that $\alpha_{i+1} \ge 1 > 0$ for all $i \in \mathbb{N}$.

## Formalization Scope & Structure

All declarations live inside `namespace Papers.arxiv_2405_06516` and are built directly on canonical `Mathlib` types (`EuclideanSpace ℂ (Fin M)`, `EuclideanSpace ℝ (Fin M)`, `Matrix (Fin M) (Fin M) ℂ`, `Matrix (Fin M) (Fin M) ℝ`, `Real.cos`, `Real.sin`, `Real.logb`, `Complex.arg`, and `Convex`).

1. **[`SystemModel.lean`](Papers/arxiv_2405_06516/SystemModel.lean)** — Section II and Section III constraints (`CL2024_FA.tex:105-161`):
   - Spatial wavenumber `wavenumber` ($v = \frac{2\pi}{\lambda} \cos \theta$), fluid-antenna steering vector `steeringVec` ($\mathbf{a}(\mathbf{t}, \theta) \in \mathbb{C}^M$), line-of-sight channel `losChannel` ($\mathbf{h}_k(\mathbf{t}) = \delta_k \mathbf{a}(\mathbf{t}, \theta_k)$), multiuser downlink SINR `userSinr` ($\gamma_k$), and multiuser sum rate `sumRate` ($\sum_{k=1}^K \log_2(1 + \gamma_k)$).
   - Transmit covariance `transmitCov` ($\mathbf{R}_w = \sum_{k=1}^K \mathbf{w}_k \mathbf{w}_k^{\mathrm{H}}$) with Hermiticity (`transmitCov_isHermitian`) and positive semidefiniteness (`transmitCov_posSemidef`), and directional radar probing power `probingPower` ($P(\mathbf{w}, \mathbf{t}, \theta) = \sum_{k=1}^K |\mathbf{a}^{\mathrm{H}}(\mathbf{t}, \theta) \mathbf{w}_k|^2$).
   - Feasible sets `bsPowerSet` ($\mathcal{C}_{\mathsf{BS}}$), `probingSet` ($\mathcal{C}_t$), `apvRangeSet` ($\mathcal{C}_{\mathsf{FR}}$), `apvSpacingSet` ($\mathcal{C}_{\mathsf{AC}}$), and `apvFeasibleSet` ($\mathcal{C}_{\mathsf{FR}} \cap \mathcal{C}_{\mathsf{AC}}$), including convexity (`convex_bsPowerSet`, `convex_apvFeasibleSet`), endpoint equivalence (`mem_apvFeasibleSet_iff_endpoints`), and exact non-emptiness characterization $(M - 1) D_0 \le D$ (`nonempty_apvFeasibleSet_iff`).

2. **[`WmmsePda.lean`](Papers/arxiv_2405_06516/WmmsePda.lean)** — Section III, Section III-A, and Appendix A (`CL2024_FA.tex:172-282`, `475-508`):
   - WMMSE auxiliary objective `wmmseObj`, closed-form equalizer `wmmseOptU` ($u_k^{\ell+1}$), and closed-form weight `wmmseOptRho` ($\rho_k^{\ell+1} = 1 + \gamma_k$), with global block optimality (`wmmseObj_le_of_wmmseOptU`, `wmmseObj_le_of_wmmseOptRho`) and exact equivalence with $-\ln 2 \cdot R_{\mathrm{sum}}$ (`wmmseObj_opt_eq_sumRate`).
   - Closed-form Euclidean projection `projBsPower` onto $\mathcal{C}_{\mathsf{BS}}$ and its global best-approximation optimality (`projBsPower_mem`, `projBsPower_isBestApprox`).
   - Appendix A rank-one Woodbury inverse `woodburyRankOneInv` (`woodbury_rankOne_mul`), dual variable `probingDualVar`, and closed-form Euclidean projection `projProbingRankOne` onto the non-convex probing power set $\mathcal{C}_t$, proving KKT stationarity, primal feasibility, complementary slackness (`projProbingRankOne_kkt`), and global optimality over $\mathcal{C}_t$ (`projProbingRankOne_isBestApprox`) for non-orthogonal inputs ($S(\boldsymbol{\xi}) > 0$).
   - PDA penalized objective `pdaPenalizedObj`, distance-majorized quadratic surrogate `pdaSurrogateUpperBound` (`pdaPenalizedObj_le_pdaSurrogateUpperBound`), closed-form beamformer update `pdaClosedFormUpdate` (`pdaMatrix_isUnit`, `pdaClosedFormUpdate_isGlobalMin`), extrapolated PDA step `pdaStep` (Algorithm 1), and monotone 3-block BSUM descent (`pda_bsum_block_descent`).

3. **[`ApvMinorization.lean`](Papers/arxiv_2405_06516/ApvMinorization.lean)** — Section III-B (`CL2024_FA.tex:287-363`):
   - Extrapolated projected gradient (EPG) inertial sequence `epgAlpha` and `epgZeta` with $\alpha_{i+1}^2 - \alpha_{i+1} = \alpha_i^2$ (`epgAlpha_sq_sub`) and $\zeta_{i+1} \in [0, 1)$ (`epgZeta_mem_Ico`).
   - Real trigonometric decomposition (`realTrigF`, `realTrigH`, `imagTrigH`, `normSq_inner_steeringVec_eq_realTrigF`, `re_inner_steeringVec_eq_realTrigH`) and exact coordinate partial derivatives of the WMMSE objective (`hasDerivAt_realTrigH_coord`, `hasDerivAt_realTrigF_coord`, `hasDerivAt_wmmseQuadPart_coord`, `epgGradWmmse_eq_of_im_eq_zero`).
   - Second-order cosine minorization `cos_ge_quadratic_minorizer` and global concave quadratic minorizer `probingMinorizer` ($g(\mathbf{t} \mid \tilde{\mathbf{t}}) = \mathbf{t}^{\mathrm{T}}\mathbf{D}\mathbf{t} - 2\mathbf{d}^{\mathrm{T}}\mathbf{t} + c$), proving global minorization (`probingPower_ge_probingMinorizer`), tightness at $\mathbf{t} = \tilde{\mathbf{t}}$ (`probingMinorizer_self_eq`), negative semidefiniteness $\mathbf{D} \preceq 0$ (`probingMinorizerMat_negSemidef`), inner-approximation (`surrogateProbingSet_subset_probingSet`), convexity and closedness of the QCQP feasible set $\mathcal{C}_q \cap \mathcal{C}_{\mathsf{FR}} \cap \mathcal{C}_{\mathsf{AC}}$ (`convex_qcqpFeasibleSet`, `isClosed_qcqpFeasibleSet`), Euclidean projection (`projQcqpFeasibleSet`, `projQcqpFeasibleSet_spec`), and the EPG update `epgStep`.

4. **[`ErrataVerification.lean`](Papers/arxiv_2405_06516/ErrataVerification.lean)** — Formalization notes counterexamples, joint simulation feasibility (`CL2024_FA.tex:423-430`), and Section III-C complexity (`CL2024_FA.tex:366-371`):
   - Compiling counterexamples `wmmseObjPrinted_counterexample` and `epgGradWmmsePrinted_counterexample` verifying the two formula discrepancies documented in `## Formalization Notes`.
   - Joint feasibility witness `simulation_joint_feasibility` showing all primal constraints and descent preconditions hold simultaneously on the Section IV simulation parameters ($M = 8, K = 2, D = 10\lambda, D_0 = \lambda/2, \lambda = 0.01, \theta = \pi/3, P_{\max} = 1, P_t = 6$).
   - Per-iteration complexity combination bound `bsum_iteration_complexity_bound`.

5. **[`../arxiv-2405.06516.lean`](Papers/arxiv_2405_06516/)** — root re-export module `Papers.arxiv_2405_06516`.

- **Scope boundary**: Section IV numerical simulation plots and empirical runtime comparisons (`Figs. 2–5`, `CL2024_FA.tex:373-462`) report MATLAB/CVX numerical experiments rather than mathematical theorems and are outside the formal proof scope.
