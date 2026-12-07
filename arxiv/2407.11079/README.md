# One-Bit MIMO Detection: From Global Maximum-Likelihood Detector to Amplitude Retrieval Approach (`arXiv:2407.11079v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, formulations, complexity reductions, global and first-order algorithms, and optimality theorems in Mingjie Shao, Wei-Kun Chen, Cheng-Yang Yu, Ya-Feng Liu, and Wing-Kin Ma, *"One-Bit MIMO Detection: From Global Maximum-Likelihood Detector to Amplitude Retrieval Approach"* (`arXiv:2407.11079v2`), proved in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The Lean 4 formalization of `maindraftarxiv.tex` (`arXiv:2407.11079v2`) records four minor typographical and notational discrepancies in the compiled preprint source. All four occur in isolated inline or algorithm displays whose intended meaning is unambiguous from surrounding equations and algorithms in the same preprint, and each is accompanied by a concrete witness theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Section II-B (Equation (3), `maindraftarxiv.tex:496`, `arXiv:2407.11079v2`) — Missing `/ 2` factor in inline standard Gaussian CDF exponent**:
   - **Compiled source**: Line 496 writes $\Phi(z) = \int_{-\infty}^{z} \frac{1}{\sqrt{2\pi}} e^{-t^2}\,dt$ while calling $\Phi$ the cumulative distribution function of the standard Gaussian distribution.
   - **Intended definition**: Unit-variance standard normal CDF $\Phi(z) = \int_{-\infty}^{z} \frac{1}{\sqrt{2\pi}} e^{-t^2/2}\,dt$, consistent with Sections II-A (`maindraftarxiv.tex:434, 484`), III-A (`maindraftarxiv.tex:548`), and III-B (`maindraftarxiv.tex:633`).
   - **Witness theorem**: `Papers.arxiv_2407_11079.unscaledGaussianHalfIntegral_ne_stdNormalCdf_zero` (`Papers/arxiv_2407_11079/ProbitLikelihood.lean`) proves that at $z = 0$ the unscaled integral differs from $\Phi(0) = 1/2$. The formalization uses `stdNormalCdf` ($\Phi$) throughout.

2. **Section III-C (Algorithm 2, `maindraftarxiv.tex:842` and `maindraftarxiv.tex:868`, `arXiv:2407.11079v2`) — Branch LP objective summation upper limit $N$ instead of $M$**:
   - **Compiled source**: Line 842 and Algorithm 2 step 5 (line 868) write $f_{\mathsf{LP}} = \sum_{i=1}^{N} [\bm w_{\mathsf{LP}}]_i$, summing up to the transmit dimension $N$.
   - **Intended definition**: $\sum_{i=1}^{M} [\bm w_{\mathsf{LP}}]_i$ over the receive-antenna dimension $M$, matching $\bm w \in \mathbb{R}^M$ and problems (6), (8), (11), and (12).
   - **Witness theorem**: `Papers.arxiv_2407_11079.errata_branchLPObj_sum_N_ne_epigraphObj` (`Papers/arxiv_2407_11079/BranchAndBound.lean`) exhibits an explicit $M = 2, N = 1$ branch LP optimal solution $(x_{\mathsf{LP}}, w_{\mathsf{LP}})$ with $\sum_{j=1}^1 [w_{\mathsf{LP}}]_j < \sum_{i=1}^2 [w_{\mathsf{LP}}]_i$. The formalization uses `epigraphObj` ($\sum_{i=1}^M w_i$) consistently.

3. **Section IV-B (gradient display, `maindraftarxiv.tex:1149`, `arXiv:2407.11079v2`) — Scalar inner-product sum written for the vector gradient $\nabla \varphi(\bm x)$**:
   - **Compiled source**: The gradient display (line 1149) writes $\nabla \varphi(\bm x) = \sum_{i=1}^{M} \langle \bm A_i \bm x, \bm\theta_i^{\ast}(\bm x) \rangle \in \mathbb{R}$.
   - **Intended definition**: $\nabla \varphi(\bm x) = \sum_{i=1}^{M} \bm A_i^\top \bm\theta_i^\star(\bm x) \in \mathbb{R}^N$, consistent with Nesterov's smoothing theorem and the explicit AR gradient step $-\sum_{i=1}^M \theta_{i,1}^\ell \bm b_i - 2\lambda \bm x_\ell$ in Algorithm 3 (`maindraftarxiv.tex:1266`).
   - **Witness theorem**: `Papers.arxiv_2407_11079.scalarPairingSum_ne_smoothedGrad_witness` (`Papers/arxiv_2407_11079/SmoothedPenaltyABB.lean`) exhibits a $M = N = 1, \rho = 1$ instance at $x = 0$ whose true Fréchet derivative (`HasGradientAt`) is $1/2 \neq 0$, whereas the literal scalar pairing sum evaluates to $0$. The formalization proves the vector gradient `smoothedGrad` (`hasGradientAt_smoothedObj`) and `arPenaltyGrad_eq`.

4. **Section IV-B (GLL line-search condition, `maindraftarxiv.tex:1222`, `arXiv:2407.11079v2`) — Penalty parameter $\lambda$ written in place of line-search step size $\eta$**:
   - **Compiled source**: The GLL line-search condition (line 1222) writes $F_\lambda(\bm x_\ell + \lambda \bm d_\ell) \leq f_r + \tau \eta \langle \nabla F_\lambda(\bm x_\ell), \bm d_\ell \rangle$, evaluating $F_\lambda$ at $\bm x_\ell + \lambda \bm d_\ell$ using the penalty parameter $\lambda$.
   - **Intended definition**: $F_\lambda(\bm x_\ell + \eta \bm d_\ell) \leq f_r + \tau \eta \langle \nabla F_\lambda(\bm x_\ell), \bm d_\ell \rangle$, matching line 1219 ("finds $\eta > 0$ decreasing from $1$") and the update $\bm x_{\ell+1} \leftarrow \bm x_\ell + \eta \bm d_\ell$ in Algorithm 3 (`maindraftarxiv.tex:1284`).
   - **Witness theorem**: `Papers.arxiv_2407_11079.not_literal_gll_lambda_step_witness` (`Papers/arxiv_2407_11079/SmoothedPenaltyABB.lean`) exhibits a box-feasible $M = N = 1, \rho = 1, \lambda = 2, \tau = 1/2$ state $x = -1/2$ with $d \neq 0$ where $x + \lambda d \notin [-1, 1]$ and $f_r + \tau \eta \langle \nabla F_\lambda(x), d\rangle < F_\lambda(x + \lambda d)$ holds for every $\eta > 0$, while `exists_isGLLAcceptable` guarantees existence of a box-feasible $\eta \in (0, 1]$ satisfying the corrected GLL inequality `IsGLLAcceptable`.

## Source & Attribution

- **Title**: *One-Bit MIMO Detection: From Global Maximum-Likelihood Detector to Amplitude Retrieval Approach*
- **Author(s)**: Mingjie Shao, Wei-Kun Chen, Cheng-Yang Yu, Ya-Feng Liu, and Wing-Kin Ma
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2407.11079 (`arXiv:2407.11079v2`, submitted 2024-07-13, updated 2024-07-16); arXiv eess.SP (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/; full legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided on an "as-is" basis without warranties of any kind, as set forth in Section 4(b) of the CC0 1.0 Universal legal code (https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2407_11079.lean` and `Papers/arxiv_2407_11079/*.lean`) and companion documentation (`Papers/arxiv_2407_11079/README.md`) constitute an AI-generated mathematical formalization adapted from `arXiv:2407.11079v2`. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, formulation, lemma, fact, complexity reduction, and algorithmic correctness proof in Sections II–IV of `arXiv:2407.11079v2`, along with the mathematical evaluation metrics and algorithm initialization in Section V (sign-mismatch ratio and active-constraint ratio), is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conditional open-conjecture hypotheses. Empirical Monte-Carlo simulation plots (BER curves and solver runtimes in Figures 1–5) are numerical experiments rather than mathematical theorems; the underlying mathematical quantities (`signMismatchRatio`, `activeConstraintRatio`, `quantizedZFSeed`) are formalized. Four minor typographical/notational discrepancies in `maindraftarxiv.tex` are logged and witnessed in [Formalization Notes](#formalization-notes).

1. **Section II-A — Probit Signal Model, Complex QPSK Embedding, and Partition Preliminaries (`Papers/arxiv_2407_11079/SignalModel.lean`)**:
   - The real probit model $\bm r = \mathrm{sgn}(\bm y)$ with $\bm y = \bm H \bm x + \bm v$ (Equation (1)), the binary hypercube $\{-1, 1\}^N$ of cardinality $2^N$ (`binaryVecFinset`, `card_binaryVecFinset`), and the box relaxation $[-1, 1]^N$ (`IsBoxVec`, `isBinaryVec_iff_isBoxVec_and_norm_sq_toLp_eq`).
   - The complex uplink MIMO model $\tilde{\bm r} = \mathcal{Q}(\tilde{\bm y})$ with $\tilde{\bm y} = \tilde{\bm H}\tilde{\bm x} + \tilde{\bm v}$ over the QPSK constellation $\{\pm 1 \pm \mathfrak{j}\}^{\tilde{N}}$ (Equation (2)) and its exact real block-matrix embedding (`complexToRealVec_signal`, `complexToRealVec_vecComplexQuantize`, `isQpskVec_iff_isBinaryVec_complexToRealVec`, `realNoiseStd_sq`).
   - Signed channel rows $\bm b_i = r_i \bm h_i$, signed matrix $\bm B = \mathrm{Diag}(\bm r)\bm H$, and combinatorial `HasEqualPartition` characterization with the two-antenna reduction matrix (`mlPartitionH`, `mlPartitionR`).

2. **Section II-B — Standard Gaussian Probit Likelihood and ML Formulation (`Papers/arxiv_2407_11079/ProbitLikelihood.lean`)**:
   - Standard Gaussian density $\phi(t) = \frac{1}{\sqrt{2\pi}} e^{-t^2/2}$ (`stdNormalPdf`) and cumulative distribution function $\Phi(z) = \int_{-\infty}^z \phi(t)\,dt$ (`stdNormalCdf`), with derivatives, symmetry, and strict monotonicity.
   - Product white Gaussian noise measures `gaussianNoiseMeasure` ($\mathcal{N}(\bm 0, \sigma^2 \bm I)$) and `complexGaussianNoiseMeasure` ($\mathcal{CN}(\bm 0, \tilde{\sigma}^2 \bm I)$), exact pushforward `map_complexToRealVec_complexGaussianNoiseMeasure`, real and complex probit likelihood derivations (`measureReal_probitObs_eq_prod_stdNormalCdf`, `measureReal_complexProbitObs_eq_prod_stdNormalCdf`), the negative log-likelihood ML objective $f(\bm x) = -\sum_{i=1}^M \log \Phi(\bm b_i^\top \bm x / \sigma)$ (Equation (3), `mlObjective`), attainment (`exists_isMLOptimal`), and the line 496 exponent witness (`unscaledGaussianHalfIntegral_ne_stdNormalCdf_zero`).

3. **Section III-A — NP-Hardness of One-Bit ML MIMO Detection (`Papers/arxiv_2407_11079/MLComplexity.lean`)**:
   - Symmetric Gaussian log-CDF minimization (Lemma 1): $\Phi(x)\Phi(-x) = \Phi(0)^2 - \left(\int_0^x \phi(t)\,dt\right)^2 \le \Phi(0)^2$ (`stdNormalCdf_mul_stdNormalCdf_neg_eq`) and $\min_{x \in \mathbb{R}} (-\log \Phi(x) - \log \Phi(-x)) = -2\log \Phi(0)$ attained uniquely at $x = 0$ (`two_mul_negLog_stdNormalCdf_zero_le`, `negLog_stdNormalCdf_add_neg_eq_iff`).
   - Algebraic and polynomial-time Karp reduction from `Partition` / `posPartitionLanguage` (Theorem 1, Equation (5)) to `oneBitMLDecisionLanguage` (`OneBitMLDecisionInst`), proving `computableInPolyTime_partitionToMLDecisionInst`, `isNPHard_oneBitMLDecisionLanguage`, and `inP_threeSAT_and_partition_of_inP_oneBitML`.

4. **Section III-B — MILP Reformulation and Delayed Constraint Generation (`Papers/arxiv_2407_11079/MLDetection.lean`)**:
   - Strict monotonicity of $-\phi(z)/\Phi(z)$ via $z\Phi(z) + \phi(z) > 0$ (`mul_stdNormalCdf_add_stdNormalPdf_pos`), convexity of $-\log \Phi(z)$ (`convexOn_negLogStdNormalCdf`) and $g_i$ (`convexOn_mlTermLoss`), supporting tangent hyperplanes (Equation (7), `mlTermLinearApprox_le_mlTermLoss`), and equivalence of ML (3), epigraph (6), and exponential-constraint MILP (8) (Fact 1, `isML3Optimal_iff_isMLOptimal`).
   - Delayed constraint generation relaxation (Equation (9)) over $\mathcal{S} \subseteq \mathcal{C}$ with $|\mathcal{C}| = M \cdot 2^N$ (`card_mlConstraintIndexFinset`), attainment (`exists_isRelaxedMILPOptimal`), lower-bound and optimality certificates (Fact 2, `epigraphObj_le_of_isRelaxedMILPOptimal`, `isML3Optimal_of_isRelaxedMILPOptimal`), strict cut growth (`card_lt_card_delayedConstraintStep`), and finite termination/global optimality of Algorithm 1 (`delayedConstraintSolve_spec`).

5. **Section III-C & Section V — Branch-and-Bound Algorithm and Active Constraint Ratio (`Papers/arxiv_2407_11079/BranchAndBound.lean`)**:
   - Branch subproblems (Equation (11), `IsBranchMILPOptimal`), LP relaxations (Equation (12), `IsBranchLPOptimal`, `exists_isBranchLPOptimal`), soundness of pruning, incumbent update, cut generation, and variable branching (`BranchWorklistInvariant`), strict potential decrease (`bnbWorklistPotential`), and finite-termination global optimality of Algorithm 2 (`branchAndBoundSolve`, `branchAndBoundSolve_spec`).
   - Initial cut seed `quantizedZFSeed`, active constraint ratio `activeConstraintRatio` (active-constraint ratio evaluation), the $M = 2, N = 1$ branch LP index witness (`errata_branchLPObj_sum_N_ne_epigraphObj`), and a non-degenerate strict-subset witness (`exists_strict_subset_bnb_witness`).

6. **Section IV-A & Section V — Amplitude Retrieval Formulations and MILP Equivalence (`Papers/arxiv_2407_11079/AmplitudeRetrieval.lean`)**:
   - Latent amplitude $\ell_1$ formulation (Equation (13)), compact `PiLp 1` form $\|\bm z - \bm B\bm x\|_1$ (Equation (14), `arCompactL1Obj_eq_l1Norm`), optimal amplitude $z_i = \max(\bm b_i^\top \bm x, 0)$ (Equation (15)), reduced AR-L1 problem (Equation (16), `isARLatentL1Optimal_iff_isAROptimal`), unscaled ML comparison (Equation (17), `arMLComparisonObj_eq_mlObjective_one`), squared-loss AR-L2 variant (Equations (18)–(19), `isARLatentL2Optimal_iff_isARL2Optimal`), MILP reformulation (Equation (20), `isARLinearOptimal_iff_isAROptimal`), algebraic AR partition reduction (`arMinVal_mlPartition_eq_zero_iff_hasEqualPartition`), and the Section V sign-mismatch ratio (`signMismatchRatio`).

7. **Section IV-B — Nesterov Smoothing, Extreme-Point Pursuit, and ABB Method (`Papers/arxiv_2407_11079/SmoothedPenaltyABB.lean`)**:
   - Simplex min-max form on `Optimization.piStdSimplex (Fin 2)` (simplex min-max reformulations), Nesterov smoothing $\varphi(\bm x)$ (Nesterov smoothed problem), unique closed-form maximizer (`smoothedInnerTerm_eq_optTheta_iff`), `HasGradientAt` and convexity (`hasGradientAt_smoothedObj`, `convexOn_smoothedObj`), and `LipschitzWith` bound with $L_\varphi = \frac{1}{\rho}\sum_{i=1}^M \sigma_{\max}(\bm A_i)^2$ (`lipschitzWith_smoothedGrad`) using `Matrix.singularValue`, plus the line 1149 gradient witness (`scalarPairingSum_ne_smoothedGrad_witness`).
   - Extreme-point pursuit penalty $F_\lambda(\bm x) = \varphi(\bm x) - \lambda \|\bm x\|_2^2$ on $[-1, 1]^N$ (extreme-point pursuit penalty) and exact equivalence with the smoothed problem whenever $\lambda > L_\varphi / 2$ (`isBinaryVec_of_isPenaltyBoxOptimal`, `isPenaltyBoxOptimal_iff_isSmoothedBinaryOptimal`).
   - ABB step sizes (`abbStepSize`), projected search direction stationarity (`abbSearchDir_eq_zero_iff`), GLL nonmonotone reference value and acceptance (`penaltyGllRefVal`, `exists_isGLLAcceptable`), and the line 1222 GLL step witness (`not_literal_gll_lambda_step_witness`).

8. **Section IV-A Complexity & Section IV-B AR Specialization (`Papers/arxiv_2407_11079/ARComplexity.lean`)**:
   - Discrete finite-precision AR decision problem (`OneBitARDecisionInst`, `oneBitARDecisionLanguage`), equivalence across reduced AR, latent $\ell_1$, and MILP formulations, polynomial-time Karp reduction from `Partition` / `posPartitionLanguage` / `threeSATLanguage` (Theorem 2 and the AR partition reduction), proving `isNPHard_oneBitARDecisionLanguage` and `inP_threeSAT_and_partition_of_inP_oneBitAR`.
   - Specialization of Nesterov smoothing and extreme-point pursuit to AR (`arObjective_eq_genericMaxObj`, `lipschitzConst_ar_eq`, `isPenaltyBoxOptimal_ar_iff_isSmoothedBinaryOptimal`).

## Module Organization

| Paper Section | Lean Module | Key Contents |
|:--- |:--- |:--- |
| Section II-A | `Papers/arxiv_2407_11079/SignalModel.lean` | Probit model (1), complex QPSK model (2) & real block embedding, `HasEqualPartition` & two-row reduction matrix |
| Section II-B | `Papers/arxiv_2407_11079/ProbitLikelihood.lean` | Gaussian PDF/CDF $\phi, \Phi$, real & complex Gaussian product noise laws, ML objective (3), attainment, line 496 formalization note witness |
| Section III-A | `Papers/arxiv_2407_11079/MLComplexity.lean` | Lemma 1 (symmetric Gaussian log-CDF bound), Theorem 1 (NP-hardness of one-bit ML detection, Equation (5)), polynomial-time Partition reduction, `IsNPHard` & $\mathrm{P} = \mathrm{NP}$ |
| Section III-B | `Papers/arxiv_2407_11079/MLDetection.lean` | Convexity of $-\log \Phi$, supporting hyperplanes (7), Fact 1, Fact 2, Algorithm 1 |
| Section III-C & Section V | `Papers/arxiv_2407_11079/BranchAndBound.lean` | Branch subproblems (11), LP relaxation (12), `BranchWorklistInvariant`, Algorithm 2, `activeConstraintRatio`, lines 842/868 formalization note witness |
| Section IV-A & Section V | `Papers/arxiv_2407_11079/AmplitudeRetrieval.lean` | AR-L1/L2 formulations (13)–(20), AR partition reduction, `signMismatchRatio` |
| Section IV-B | `Papers/arxiv_2407_11079/SmoothedPenaltyABB.lean` | Nesterov smoothing & gradient, `LipschitzWith` & `HasGradientAt`, EXPP equivalence, ABB & GLL (Algorithm 3), lines 1149/1222 formalization note witnesses |
| Section IV-A & IV-B bridge | `Papers/arxiv_2407_11079/ARComplexity.lean` | Theorem 2 (NP-hardness of AR detection), `IsNPHard` for `oneBitARDecisionLanguage`, specialization of smoothing/EXPP to AR |
| Umbrella | `Papers/arxiv_2407_11079.lean` | Top-level public export of all eight modules for `arXiv:2407.11079v2` |
