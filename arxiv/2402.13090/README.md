# Formalization of *Fast and memory-efficient optimization for large-scale data-driven predictive control* (`arXiv:2402.13090v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record one algebraic sign discrepancy found in the compiled LaTeX source of
Philipp Schmitz, Manuel Schaller, Matthias Voigt, and Karl Worthmann, *Fast and memory-efficient
optimization for large-scale data-driven predictive control* (`arXiv:2402.13090v1`,
`main.tex`).

### 1. Constant-Term Sign in the Expanded Augmented Lagrangian (`main.tex`, Section 4.1, lines 304–306, `arXiv:2402.13090v1`)

- **Source location**: Section 4.1 (*Outer loop: Augmented Lagrangian*), `main.tex`, lines 304–306
  (`arXiv:2402.13090v1`), unnumbered `align*` display defining $\mathcal{L}(z, \lambda; \mu)$.
- **Note**: Line 304 defines the augmented Lagrangian as
  $$\mathcal{L}(z, \lambda; \mu) := \frac{1}{2} z^\top \mathcal{S} z + \frac{\mu}{2} \|\mathcal{P} z - x^0\|_2^2 - \lambda^\top (\mathcal{P} z - x^0),$$
  and lines 305–306 expand this expression as
  $$\frac{1}{2} z^\top (\mathcal{S} + \mu \mathcal{P}^\top \mathcal{P}) z - (\mu x^0 + \lambda)^\top \mathcal{P} z + \left(\frac{\mu}{2} x^0 - \lambda\right)^\top x^0.$$
  Expanding $-\lambda^\top (\mathcal{P} z - x^0) = -\lambda^\top \mathcal{P} z + \lambda^\top x^0$
  contributes $+\lambda^\top x^0$ rather than $-\lambda^\top x^0$ to the $z$-independent constant
  term, so the defined augmented Lagrangian exceeds the displayed quadratic expansion on lines
  305–306 by $2 \lambda^\top x^0$. Because this constant offset does not depend on $z$, the
  subproblem gradient $\nabla_z \mathcal{L}(z, \lambda_k; \mu_k)$ (`main.tex`, line 340), exact
  line-search step size $\alpha_j$ (`main.tex`, line 344), and Algorithms 1 and 2 are completely
  unaffected.
- **Lean counterexample on genuine DeePC data**: In
  `Papers/arxiv_2402_13090/AugmentedLagrangian.lean` (`namespace Papers.arxiv_2402_13090`):
  - `Papers.arxiv_2402_13090.augLagrangian_sub_paperLiteralQuadratic` proves the exact identity
    `augLagrangian S P xInit z lam mu - augLagrangianPaperLiteralQuadratic S P xInit z lam mu = 2 * (lam ⬝ᵥ xInit)`
    (and `Papers.arxiv_2402_13090.augLagrangian_eq_paperLiteralQuadratic_iff` proves equality
    holds if and only if `lam ⬝ᵥ xInit = 0`).
  - `Papers.arxiv_2402_13090.deePC_shiftData_augLagrangian_ne_paperLiteralQuadratic` instantiates
    a controllable two-state, single-input LTI system (`shiftControllableA`, `shiftControllableB`,
    $n = 2, m = 1$) with a length-$7$ trajectory (`shiftDataX`, `shiftDataU`) whose input is
    persistently exciting of order $L + n = 4$ for horizon $L = 2$, positive definite cost weights
    $Q = I_2, R = I_1$, penalty parameter $\mu = 1 > 0$, initial state $x^0 = [1, 0]^\top$,
    multiplier $\lambda = [1, 0]^\top$, and $z = 0$, satisfying every standing and local assumption
    of the paper while `augLagrangian ≠ augLagrangianPaperLiteralQuadratic`.
- **Formalized statement**: Replacing $-\lambda$ by $+\lambda$ in the $z$-independent constant term
  yields the exact identity
  $$\mathcal{L}(z, \lambda; \mu) = \frac{1}{2} z^\top (\mathcal{S} + \mu \mathcal{P}^\top \mathcal{P}) z - (\mu x^0 + \lambda)^\top \mathcal{P} z + \left(\frac{\mu}{2} x^0 + \lambda\right)^\top x^0,$$
  proved under standard Lean axioms for all $z, \lambda, \mu$ in
  `Papers.arxiv_2402_13090.augLagrangian_eq_expanded` and
  `Papers.arxiv_2402_13090.augLagrangian_eq_quadModel`.

## Source & Attribution

- **Title**: *Fast and memory-efficient optimization for large-scale data-driven predictive control*
- **Author(s)**: Philipp Schmitz, Manuel Schaller, Matthias Voigt, Karl Worthmann
- **Copyright**: Copyright © 2024 Philipp Schmitz, Manuel Schaller, Matthias Voigt, Karl Worthmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.13090 (`arXiv:2402.13090v1`, submitted 2024-02-20); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2402_13090.lean` and `Papers/arxiv_2402_13090/`) and companion `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2402.13090v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, matrix factorizations, rank identities,
quadratic optimal control equivalences, quasi-Newton and augmented Lagrangian convergence
guarantees, Karush–Kuhn–Tucker (KKT) optimality characterizations, and asymptotic memory and
arithmetic-complexity bounds of `arXiv:2402.13090v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorems or unproven
conjecture hypotheses. All declarations reside inside `namespace Papers.arxiv_2402_13090`.

- **Formalized mathematical content (Sections 1–5)**:
  - Discrete-time linear time-invariant (LTI) dynamics $x_{k+1} = A x_k + B u_k$, block Hankel-like
    matrices $H_L(w_N)$, persistency of excitation, minimum signal-length bound
    $N \ge (m + 1)(L + n) - 1$, and Willems' fundamental lemma (Lemma 1), together with controllable
    shift-register witnesses and sharpness counterexamples.
  - Equivalence between the model-based optimal control problem (OCP) and the data-enabled
    quadratic program (DOCP) — including the setpoint-tracking linear-term extension — together with
    unique solvability of the optimal trajectory under positive definite stage weights $Q, R$ and
    exact rank identities $\mathrm{rank}(\mathcal{S}) = m L + n$ and
    $\mathrm{rank}(\mathcal{P}) = n$.
  - Row-reversal Toeplitz-like permutation $T$, circulant block-Toeplitz embedding $C$ (with channel
    identification via `Matrix.circulant`), discrete Fourier transform (DFT) spectral factorization
    $C = \widetilde{F}\Lambda F^{-1}$ and adjoint factorization, and three-step matrix-free
    evaluation of $H_L(w_N) z$, $H_L(w_N)^\top y$, $\mathcal{S} z$, and
    $\nabla_z \mathcal{L}(z, \lambda; \mu)$.
  - Dense-matrix versus trajectory storage bounds, all nine single-parameter $\mathcal{O}$ (and
    sharp $\Theta$) complexity entries of Table 2 as $n \to \infty$, $m \to \infty$, and
    $L \to \infty$, strict $\mathrm{o}(L^2)$ horizon speedup of DFT-based multiplication, and
    Remark 2 $7$-smooth FFT-friendly signal-length selection via `Nat.smoothNumbers 8`.
  - Augmented Lagrangian objective $\mathcal{L}(z, \lambda; \mu)$, genuine Euclidean Fréchet
    gradient formula, exact quadratic line search, inverse-Hessian BFGS (`Algorithm 2`)
    well-posedness and exact $\le m L + n$-step finite termination on rank-deficient positive
    semidefinite subproblems, the matrix-free limited-memory `lBFGS` two-loop operator, KKT residual
    characterization (`Section 5`), the nonzero singular-value effective condition number $\kappa$
    on $\mathcal{S}$ and $\mathcal{B}\mathcal{S}$ (`Section 5`, Footnote 1), stopping-tolerance
    (`\delta > 0`) stationarity bounds, and global KKT and trajectory convergence of the outer
    augmented Lagrangian method (`Algorithm 1`).
- **Empirical benchmark scope note (Section 5)**:
  - Section 5 reports empirical `MATLAB R2023b` runtime, iteration-count, condition-number, and
    residual plots on randomly drawn sparse systems (`n = 100..500`, `m = L = 50, 100`). Those
    hardware- and RNG-specific numerical experiments are outside deductive formalization; all
    mathematical definitions and structural statements appearing in Section 5 (setpoint tracking,
    $7$-smooth FFT length selection, KKT residual $r_k$, and effective condition number $\kappa$)
    are formalized, alongside an explicit end-to-end rank-deficient DeePC benchmark witness
    (`n = 2, m = 1, L = 2, N = 7`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 1 & Section 2 (`eq:LTI`, `H_L`, `rm:length`) | `Papers/arxiv_2402_13090/Hankel.lean` | `IsLTITrajectory`, `blockHankel`, `blockHankelFlat`, `initialBlockProj`, `IsPersistentlyExciting`, `signal_length_ge_of_isPersistentlyExciting` |
| Section 2 (`lem:fl`, `eq:Hankel_description`) | `Papers/arxiv_2402_13090/FundamentalLemma.lean` | `rank_fromRows_initialBlockProj_blockHankel`, `rank_initialBlockProj_mul_blockHankel`, `willems_fundamental_lemma`, shift-register witnesses & sharpness counterexamples |
| Section 2 (`eq:ocp`, `eq:docp`, `eq:S`, $\mathcal{P}$, ranks) | `Papers/arxiv_2402_13090/PredictiveControl.lean` | `ocpCost`, `IsOCPOptimal`, `deePCMatrixS`, `deePCMatrixP`, `docpCost`, `IsDOCPOptimal`, `ocpTrackingCost`, `docpTrackingCost`, `posSemidef_deePCMatrixS`, `rank_deePCMatrixS`, `rank_deePCMatrixP` |
| Section 2 (OCP–DOCP equivalence & unique solvability) | `Papers/arxiv_2402_13090/OCPEquivalence.lean` | `isOCPOptimal_iff_exists_isDOCPOptimal`, `isDOCPOptimal_iff_isOCPOptimal_trajectory`, `isOCPTrackingOptimal_iff_exists_isDOCPTrackingOptimal`, `existsUnique_isOCPOptimal`, `not_posDef_deePCMatrixS_shiftData` |
| Section 2 (`tab:mem_cons`, dense vs trajectory memory) | `Papers/arxiv_2402_13090/MemoryScaling.lean` | `minPESignalLength`, `minPEDecisionDim`, `denseMatrixEntryCount`, `trajectoryEntryCount`, `minPEDecisionDim_sq_le_denseMatrixEntryCount`, `trajectoryEntryCount_isLittleO_denseMatrixEntryCount_horizon` |
| Section 3.1 (`sec:dft`, `eq:perm`, circulant embedding) | `Papers/arxiv_2402_13090/CirculantEmbedding.lean` | `combinedSignal`, `blockReversePerm`, `toeplitzLikeMatrix`, `circulantBlockToeplitz`, `circulantBlockToeplitz_fiber_eq_transpose_circulant`, `toeplitzLikeMatrix_eq_trunc_circulant_pad` |
| Section 3.1 & Section 3.2 ($C = \widetilde{F}\Lambda F^{-1}$, 3-step DFT) | `Papers/arxiv_2402_13090/DFTFactorization.lean` | `fourierMatrix`, `liftedFourierMatrix`, `dftSymbolDiag`, `inv_fourierMatrix`, `circulantBlockToeplitz_map_ofReal_eq`, `dftHankelMulVec_eq_blockHankel_mulVec`, `dftHankelTransposeMulVec_eq_transpose_mulVec` |
| Section 3.2 (`tab:2`, DFT vs naive complexity) | `Papers/arxiv_2402_13090/Complexity.lean` | `invDftStageCost`, `symbolDiagStageCost`, `dftSignalCost`, `dftMatVecCost`, `naiveFactoredCost`, `precomputedMatVecCost`, all nine `IsBigO` / `IsTheta` Table 2 bounds, `IsLittleO` horizon speedups |
| Section 3.2 (`rm:fft`) & Section 5 ($7$-smooth FFT lengths) | `Papers/arxiv_2402_13090/SmoothSignalLength.lean` | `mem_smoothNumbers_eight_iff`, `primePow_prod_mem_smoothNumbers_eight`, `fftRadixTwoLength`, `dftSignalCost_fftRadixTwoLength_isTheta_dftMatVecCost_horizon`, `simulationDim_exists_strict_smoothNumbers_eight_lt_radixTwo` |
| Section 4.2 (`alg:bfgs`, PSD quadratic BFGS) | `Papers/arxiv_2402_13090/QuadraticBFGS.lean` | `quadModel`, `quadGrad`, `hasGradientAt_quadModel`, `quadExactLineSearch`, `quadModel_strict_min_along_line`, `BFGSQuadState`, `bfgsQuadStep`, `bfgsQuadRun`, `bfgsQuadSeq`, `posDef_bfgsQuadStep_H` |
| Section 4.2 (`lBFGS`, $\le \mathrm{rank}$ termination) & Section 5 ($\kappa$) | `Papers/arxiv_2402_13090/BFGSTermination.lean` | `exists_le_rank_quadGrad_bfgsQuadSeq_eq_zero`, `exists_le_rank_bfgsQuadRun_converged`, `lbfgsApply`, `lbfgsApply_eq_foldr_bfgsInvUpdate_mulVec`, `effectiveCondNumber`, `exists_rankDeficient_quadBFGS_witness` |
| Section 4.1 & Section 4.2 (augmented Lagrangian & DFT coupling) | `Papers/arxiv_2402_13090/AugmentedLagrangian.lean` | `augLagrangian`, `augLagrangian_eq_expanded`, `deePC_shiftData_augLagrangian_ne_paperLiteralQuadratic`, `hasGradientAt_augLagrangian`, `deePC_bfgsQuadSeq_terminates_le_rank`, `dftDeePCMatrixSMulVec_eq`, `dftAugLagrangianGrad_eq` |
| Section 4.1 (`alg:al`, `δ > 0`) & Section 5 ($r_k$, $\kappa(\mathcal{B}\mathcal{S})$) | `Papers/arxiv_2402_13090/KKTResidual.lean` | `docpKKTResidual`, `isDOCPOptimal_iff_existsUnique_docpKKTResidual_eq_zero`, `one_le_effectiveCondNumber_preconditioned`, `AugLagIterate`, `augLagInexactBFGSSeq`, `norm_stationarity_augLagInexactBFGSSeq_le` |
| Section 4.1 (`alg:al`) & Section 5 (global KKT & trajectory convergence) | `Papers/arxiv_2402_13090/OuterConvergence.lean` | `augLagBFGSSeq`, `augLagBFGSSeq_lyapunov_eq`, `norm_constraint_augLagBFGSSeq_le`, `tendsto_lam_augLagBFGSSeq`, `tendsto_docpKKTResidual_augLagBFGSSeq`, `deePC_augLagBFGSSeq_converges`, `deePC_shiftData_endToEnd_benchmark` |
| Umbrella export | `Papers/arxiv_2402_13090.lean` | Re-exports all fourteen modules above |
