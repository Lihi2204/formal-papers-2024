# Simultaneous Model Discovery and State Estimation Under High Data Corruption

## Formalization Notes

The notes below record two minor counting discrepancies encountered when formalizing the compiled
manuscript `Manuscript.tex` (`arXiv:2406.06707`, Teddy Meissner and
Karl Glasner, *Simultaneous model discovery and state estimation under high data corruption*, DOI
`10.1137/24m1681008`). Neither affects the validity or practical behavior of the proposed hybrid
regression and sparse model-selection framework.

---

### 1. Distinct Candidate Masks vs. Unmemoized Loop Iterations in Algorithm 1

- **Source location**: `Manuscript.tex`, Section 3.2
  (, line 476) and Algorithm 1
  (, lines 491–533) of `arXiv:2406.06707`.
- **Source statement**: Line 476 states: *"The algorithm requires at most
  $\lceil \frac{p}{k_0} \rceil + k_0 + 1$ iterations, where $\lceil \cdot \rceil$ denotes the
  ceiling function."*
- **Explanation**: Along a fixed parameter-magnitude priority ranking, the number of **distinct
  candidate masks** $M'$ evaluated before Algorithm 1 halts is indeed bounded above by
  $\lceil p / k_0 \rceil + k_0 + 1$. However, in the unmemoized `while True` loop written in
  Algorithm 1 (lines 501–521), entering the backward recovery stage restores one term at a time
  starting from the coarse-accepted mask $M_{m_c}$. If all $k_0 - 1$ intermediate masks
  $M_{m_c + 1}, \dots, M_{m_c + k_0 - 1}$ strictly improve the BIC score, the loop must perform one
  additional iteration that re-evaluates the previously rejected coarse-stage mask $M_{m_c + k_0}$
  in order to observe $IC' \ge IC^\star$ and execute `break` at line 517. This re-evaluation adds
  one loop iteration beyond the distinct-mask bound (and one further coarse step if coarse pruning
  accepts the empty mask $M_0 = \emptyset$ before testing fine pruning).
- **Counterexample on genuine carriers**:
  `Papers.arxiv_2406_06707.exists_genuine_hybridBIC_seven_iter_counterexample` (in
  `Papers/arxiv_2406_06707/StepwiseCounterexample.lean`) constructs an explicit 6-term
  linear-in-parameters candidate library $N(u; \theta) = N_0(u) + \sum_{k=1}^6 \theta_k N_k(u)$ on
  an 8-dimensional state/observation space ($p = 6$, $k_0 = 3$, $|D| = 8$, $\lambda = 1 > 0$,
  Mohimani weight $r = 1/300 > 0$, $\varepsilon = 1 > 0$) with exact global minimizers of both the
  unpenalized `hybridLoss` and the Mohimani-penalized `sparseHybridLoss` for every subset mask
  $M \subseteq \mathrm{Fin}\, 6$. For $(p, k_0) = (6, 3)$, the stated formula evaluates to
  $\lceil 6 / 3 \rceil + 3 + 1 = 6$, and Algorithm 1 evaluates exactly $6$ distinct masks
  ($M_6, M_3, M_0, M_2, M_4, M_5$), yet remains unhalted after $6$ iterations (when $M_6$ is
  re-queued) and halts at iteration $7 = \lceil 6 / 3 \rceil + 3 + 2$ (both along the fixed
  full-library ranking $\theta^\dagger(\mathbf{1})$ and along the dynamic per-step solver ranking
  $\theta^\dagger(M)$).
- **Amended statements**:
  - `Papers.arxiv_2406_06707.card_evaluatedMasks_le` (`StepwiseComplexity.lean`): proves the
    stated bound $\lceil p / k_0 \rceil + k_0 + 1$ for the cardinality of `evaluatedMasks` (so a
    memoized implementation caching `icOf` solves at most $\lceil p / k_0 \rceil + k_0 + 1$ distinct
    subproblems).
  - `Papers.arxiv_2406_06707.halted_iterate_repaired_bound_of_empty_not_accepted`
    (`StepwiseComplexity.lean`): proves the sharp unmemoized bound
    $\lceil p / k_0 \rceil + k_0 + 2$ whenever coarse pruning does not accept the empty model.
  - `Papers.arxiv_2406_06707.halted_iterate_repaired_bound_unconditional`
    (`StepwiseComplexity.lean`): proves the unconditional sharp unmemoized bound ($p + 2$ for
    $k_0 = 1$ and $\lceil p / k_0 \rceil + k_0 + 3$ for $k_0 \ge 2$), alongside the ranking-free
    Lyapunov termination bound `halted_iterate_stepwiseMaxFuel` ($2p + 5$).

---

### 2. Column and Parameter Count of the Displayed Colpitts Candidate Library

- **Source location**: `Manuscript.tex`, Section 5.4
  (, , lines 1024–1030) of `arXiv:2406.06707`.
- **Source statement**: Lines 1024–1028 display the 3-row candidate library whose columns are the
  multinomials in $(x_1, x_2, x_3)$ up to degree $2$:
  $$1,\; x_1,\; x_2,\; x_3,\; x_1 x_2,\; x_1 x_3,\; x_2 x_3,\; x_1^2,\; x_2^2,\; x_3^2,\; e^{a x_1},$$
  followed on line 1030 by: *"where $\theta \in \mathbb{R}^{3 \times 12}$ is a linear coefficient
  matrix, thus there are $37$ coefficients to optimize over including the nonlinear coefficient
  $a$."*
- **Explanation**: In dimension $d = 3$, the space of monomials of total degree at most $p = 2$ has
  cardinality $\binom{3 + 2}{2} = 10$ ($1$ constant, $3$ linear, and $6$ quadratic terms, all
  explicitly listed in lines 1025–1027). Appending the single exponential basis function
  $e^{a x_1}$ gives $10 + 1 = 11$ columns rather than $12$, so $\theta$ has $3 \times 11 = 33$
  linear entries and $33 + 1 = 34$ total scalar parameters including $a$ (rather than $3 \times 12 +
  1 = 37$).
- **Formal verification and amended statement**:
  `Papers.arxiv_2406_06707.card_colpitts_library` and
  `Papers.arxiv_2406_06707.card_colpitts_total_params_ne_37` (in
  `Papers/arxiv_2406_06707/BenchmarkSystems.lean`) prove on the genuine multi-index carrier
  `Option (monomialExponentsLe 3 2)` that `Fintype.card (Option (monomialExponentsLe 3 2)) = 11`,
  `3 * Fintype.card (Option (monomialExponentsLe 3 2)) = 33`, and
  `3 * Fintype.card (Option (monomialExponentsLe 3 2)) + 1 = 34` (with `11 ≠ 12` and `34 ≠ 37`),
  while `evalColpittsLibrary_colpittsTheta` and `rescaleVectorField_colpittsField` verify exact
  realization and state-rescaling closure of `colpittsField` on this 11-column library.

## Source & Attribution

- **Title**: *Simultaneous model discovery and state estimation under high data corruption*
- **Author(s)**: Teddy Meissner, Karl Glasner
- **Copyright**: Copyright © 2026 Teddy Meissner, Karl Glasner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.06707 (`arXiv:2406.06707`); DOI: https://doi.org/10.1137/24m1681008; SIAM Journal on Applied Dynamical Systems
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Scope

This directory contains a Lean 4 formalization of the mathematical theory, algorithms, truncation
estimates, sparse Hessian recovery theorems, optimization method, evaluation metrics, and benchmark
dynamical system properties in `arXiv:2406.06707` (`Manuscript.tex`).

- **Axioms**: Every theorem in `Papers/arxiv_2406_06707/` (and in the companion graph-coloring leaf
  `PaperLib/Combinatorics/SimpleGraph/StarColoring.lean`) is proved under **standard Lean
  axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero
  open-conjecture hypotheses.
- **Empirical content**: Numerical Monte Carlo experiments, timing comparisons, and boxplot
  summaries in Section 5 are empirical rather than theorem-bearing; all mathematical definitions,
  asymptotic limits, algorithmic guarantees, discretization bounds, sparse AD identities, and
  library expressibility/impossibility results in Sections 2–5 and Appendices A–B are formalized.
- **Notation note on Section 5.2 (`\eqref{Eqn: Lorenz}`)**: In lines 845–847 of the compiled
  manuscript, the Lorenz display is printed as $\dot{y} = x(\rho - z) + y$ and
  $\dot{z} = xy - \beta y$ (whereas Lorenz 1963 has $-y$ and $-\beta z$). Because this is an ODE
  benchmark definition rather than a theorem failure, `BenchmarkSystems.lean` formalizes both the
  compiled vector field `lorenzField` and `classicalLorenzField`, proving exact 7-term support
  realizations in the $p = 3$ and $p = 4$ nonconstant multinomial libraries for both.
- **Statement discrepancies**: Two minor counting discrepancies in `arXiv:2406.06707` (the Section
  3.2 line 476 distinct-mask vs. unmemoized loop-iteration bound for Algorithm 1, and the Section
  5.4 line 1030 column/parameter count for the displayed Colpitts library) are documented with
  verified repairs and counterexamples in `## Formalization Notes`.

---

## Section-to-Module Mapping

| Manuscript Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| §2 Problem formulation (, eqs. `(2.1)`–`(2.3)`, `(2.5)`) | `Papers/arxiv_2406_06707/HybridRegression.lean` | Observation restriction `obsRestrict` / `obsRestrictCLM`, `gaussianDataLikelihood`, `approxLogLikelihood`, `hybridLoss`, `profileHybridObj`, `sparseHybridLoss`, and joint-minimization / profile-likelihood equivalence `isMinOn_prod_univ_hybridLoss_iff_isMaxOn_approxLogLikelihood` |
| §2 Asymptotic regimes ($\lambda \to 0^+$ and $\lambda \to +\infty$, eq. `(2.4)`) | `Papers/arxiv_2406_06707/HybridAsymptotics.lean` | Small-$\lambda$ nonlinear least-squares convergence (`tendsto_hybridLoss_div_lam_of_differentiableAt`, `tendsto_profileHybridObj_div_lam_nhdsWithin_zero`, `tendsto_of_hybridLoss_le_uStar_nhdsWithin_zero`), large-$\lambda$ SINDy residual decoupling (`decoupledLargeLamObj`, `isMinOn_decoupledLargeLamObj_iff`, `tendsto_profileHybridObj_univ_atTop`), and concrete nonlinear 2D witness `exists_fin_two_nonlinear_hybrid_regression_witness` |
| §3.0–3.1, §3.3 Sparse penalties, BIC/AIC & cross-validation (eqs. `(3.1)`–`(3.2)`) | `Papers/arxiv_2406_06707/SparseSelection.lean` | Linear candidate library `linearLibraryResidual`, binary mask `maskParam`, Mohimani penalty `mohimaniPenalty` ($C^\infty$ smoothness and exact $\varepsilon \to 0$ limit to `EuclideanSpace.l0Norm`), `schwarzBIC`, `akaikeAIC` (`akaikeAIC_lt_schwarzBIC_iff`), `hybridBIC`, stratified infimum `iInf_eq_iInf_sparsityStratifiedInf`, and finite validation grid `exists_isMinOn_validationMisfitSq` / `card_benchmarkHyperparamGrid` |
| §3.2 Model selection (Algorithm 1, discrete-convex optimality) | `Papers/arxiv_2406_06707/StepwiseAlgorithm.lean` | Lexicographic magnitude ranking `leByMag`, `updateMask` (`card_updateMask_forward`, `card_updateMask_backward`), nested masks `topMask`, transition system `stepwiseStep`, universal Lyapunov termination `halted_iterate_stepwiseMaxFuel`, incumbent optimality `icOf_mStar_le_of_evaluated`, and `isMinOn_univ_of_isDiscreteConvex` |
| §3.2 Stepwise complexity & amended bounds | `Papers/arxiv_2406_06707/StepwiseComplexity.lean` | Distinct-mask bound `card_evaluatedMasks_le` ($\le \lceil p/k_0\rceil + k_0 + 1$), sharp repaired unmemoized loop bounds `halted_iterate_repaired_bound_of_empty_not_accepted` and `halted_iterate_repaired_bound_unconditional`, and `stepwise_globalMin_of_isDiscreteConvex` |
| §3.2 Genuine-carrier 7-step counterexample | `Papers/arxiv_2406_06707/StepwiseCounterexample.lean` | `exists_genuine_hybridBIC_seven_iter_counterexample` ($p = 6, k_0 = 3, |D| = 8$) on `hybridLoss`, Mohimani `sparseHybridLoss`, and `hybridBIC` |
| §3.4 Implicit midpoint discretization (eqs. `(3.3)`–`(3.6)`) | `Papers/arxiv_2406_06707/MidpointDiscretization.lean` | `odeResidual`, `midpointStepResidual`, `midpointTrajectoryResidual`, $O(\Delta t^2)$ local consistency (`norm_midpointStepResidual_le`, `norm_midpointTrajectoryResidual_le`), cubic sharpness `exists_cubic_ode_midpoint_quadratic_truncation`, `discreteSparseHybridLoss` rescaling equivalences, and Hadamard row-sum `hadamardRowSum` |
| §4 & Appendix B Sparse AD Hessian recovery & Levenberg–Marquardt (eq. `(4.1)`, Alg. 2) | `Papers/arxiv_2406_06707/SparseOptimization.lean` & `PaperLib/Combinatorics/SimpleGraph/StarColoring.lean` | Hilbert-space AD HVP `hasGradientAt_inner_gradient` on `TauCeti.hessianOperator`, `euclidHessianMatrix`, star-coloring symmetric matrix recovery `SimpleGraph.reconstructSymmMatrix`, 3-HVP scalar and $3d$-HVP block-path midpoint Hessian recovery (`reconstruct_midpoint_hessian_from_three_hvps`, `reconstruct_block_midpoint_hessian_from_three_mul_d_hvps`), and generalized LM (`existsUnique_lmStep`, `lmPredictedDecrease_pos`, `tendsto_smul_lmStep_atTop`, `exists_nonquadratic_lm_strict_decrease_witness`) |
| §5 Evaluation metrics, rescaling & multinomial libraries | `Papers/arxiv_2406_06707/EvaluationAndLibraries.lean` | `relFrobeniusError`, `truePositivityRatio` (`truePositivityRatio_eq_jaccard`, `truePositivityRatio_eq_one_iff`), `monomialExponentsLe` / `nonconstMonomialExponentsLe` stars-and-bars counts (`card_monomialExponentsLe`), column scaling `scaleColumnsLinearEquiv`, and state rescaling `rescaleVectorField` / `recoverScaledCoeffs` |
| §5.1–5.4 & Appendix A Benchmark ODEs & library insufficiency | `Papers/arxiv_2406_06707/BenchmarkSystems.lean` | Van der Pol (`vanDerPolField`, 4-point diagonal obstruction & `vanDerPol_insufficient_library_p2`), Lorenz (`lorenzField`, `classicalLorenzField`), cyclic Lorenz-96 (`lorenz96Field`, shift equivariance, 20-term $d=5$ realization), and Colpitts (`colpittsField`, `card_colpitts_library`, state-rescaling closure, and polynomial impossibility `colpitts_not_realizable_mvPolynomial` / `colpitts_not_realizable_monomialMatrix`) |
