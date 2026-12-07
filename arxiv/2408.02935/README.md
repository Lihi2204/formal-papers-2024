# Numerical Ergodicity of Stochastic Allen--Cahn Equation driven by Multiplicative White Noise

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, and proofs in
Zhihui Liu, *"Numerical Ergodicity of Stochastic Allen--Cahn Equation driven by Multiplicative White
Noise"* (`arXiv:2408.02935v2`, Commun. Math. Res. 41 (2025), no. 1, 30--44), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Numerical Ergodicity of Stochastic Allen--Cahn Equation driven by Multiplicative White Noise*
- **Author(s)**: Zhihui Liu
- **Copyright**: Copyright © 2024--2025 Zhihui Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.02935v2 (`arXiv:2408.02935v2`, updated 2025-11-13); DOI: https://doi.org/10.4208/cmr.2024-0042; Commun. Math. Res. 41 (2025), no. 1, 30--44
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All mathematical definitions, intermediate lemmas, propositions, and main theorems from Sections 1--3
of the paper, together with the concrete Section 4 benchmark verification ($\epsilon = 1/2$,
$g(\xi) = 2 + \sin(\xi^2)$, $\tau = 1/20$, $N = 10$, initial data
$X_0(\xi) = \sin(\pi\xi), \pm \sum_{k=1}^{10} \sin(k\pi\xi)$, and test observables
$\phi_1(x) = e^{-\|x\|^2}$, $\phi_2(x) = \sin(\|x\|^2)$, $\phi_3(x) = \|x\|^2$), are formalized
inside `namespace Papers.arxiv_2408_02935` and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). The empirical Monte Carlo trajectory time-average
plot in Section 4 (Figure 1, `time_average.jpg`) is a numerical illustration of the proved
Theorem 3.2 and the formal benchmark results `benchmark_allenCahn_uniquely_ergodic`,
`benchmark_allenCahn_testFun_cesaro_limit`, and `benchmark_dieg_lyapunov_moment_bound`.

## Module Structure

- `Papers/arxiv_2408_02935/Defs.lean`: Section 2.1 Dirichlet Laplacian eigenpairs on $(0, 1)$,
  spectral Galerkin subspace $V_N$, fractional Sobolev norms $\|\cdot\|_\theta$, dual pairing
  ${}_1\langle \cdot, \cdot \rangle_{-1}$, Poincaré inequality (2.2), Assumptions 2.1 and 2.2,
  Nemytskii drift and diffusion operators $F$ and $G$, Galerkin monotonicity (2.9) and coercivity
  (2.10), positive definiteness of the projected diffusion covariance matrix, and Section 2.2
  discrete operators $\Delta_N$, $S_{N,\tau}$, and $\hat F$.
- `Papers/arxiv_2408_02935/Solvability.lean`: Section 2.2 Lemma 2.1 (strong monotonicity,
  bijectivity, open map, and homeomorphism property of $\hat F$, unique solvability of the DIEG
  scheme, mild-form representations (2.14)--(2.15), and the discontinuous-drift counterexample
  `lemma2_1_counterexample_discontinuous_drift`) and Section 2.3 Markov transition kernel $P$,
  Markov semigroup $P_n$, invariant probability measures, and Cesàro $L^2(\mu)$ ergodic convergence
  (2.21).
- `Papers/arxiv_2408_02935/StochConv.lean`: Section 3.1 discrete stochastic convolution $W^N_j$
  (3.1), conditional Gaussian increment specification `IsCondGaussianNoise`, martingale property of
  `stochConvModeProcess`, and Lemma 3.1 (uniform fractional Sobolev and $L^q(0, 1)$ moment bounds
  (3.2) via discrete Burkholder--Davis--Gundy and Gaussian moment bounds).
- `Papers/arxiv_2408_02935/Lyapunov.lean`: Section 3.1 shifted auxiliary process
  $Y^N_j = X^N_j - W^N_j$ satisfying (3.4), inductive $L^2(\mu)$-integrability of DIEG iterates,
  Proposition 3.1 ($\tau$-uniform geometric and literal factor-1 eq. (3.3) Lyapunov moment bounds),
  and Remark 3.1 (quadratic Lyapunov drift inequality).
- `Papers/arxiv_2408_02935/Ergodicity.lean`: Section 3.2 Proposition 3.2 (equivalence of transition
  probabilities and uniqueness of the invariant probability measure), iterated Markov kernel
  exponential-decay Lyapunov bounds, Theorem 3.1 (unique ergodicity and Cesàro $L^2(\mu)$
  convergence of DIEG for general monotone coercive SPDEs), Remark 2.1 (verification of Assumption
  2.1 for the cubic Allen--Cahn drift), Theorem 3.2 (unique ergodicity and Cesàro $L^2(\mu)$
  convergence of DIEG for the 1D stochastic Allen--Cahn equation), and Section 4 unique-ergodicity
  benchmark verification.
- `Papers/arxiv_2408_02935/MarkovChain.lean`: Canonical Ionescu--Tulcea path-law verification of
  `IsCondGaussianNoise` (`hasCondGaussianNoise_diegMarkovChain`), unconditional Proposition 3.1
  moment decay on `markovChainLaw ν₀ κ` (`diegMarkovChain_lyapunov_moment_bound`), and complete
  Section 4 benchmark instantiations for all three initial data and test observables.

## Source-to-Lean Correspondence

| Paper Reference | Description | Lean Declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| Section 2.1, eq. (2.1) | Dirichlet Laplacian eigenpairs $(\lambda_k, e_k)$ on $(0, 1)$, $-\Delta e_k = \lambda_k e_k$, $L^2$ orthonormality, and Parseval identity | `lambdaOne`, `dirichletEigenvalue`, `dirichletEigenfun`, `neg_deriv_deriv_dirichletEigenfun`, `integral_dirichletEigenfun_mul`, `integral_deriv_dirichletEigenfun_mul`, `hasSum_sq_integral_mul_dirichletEigenfun` | `Defs.lean` |
| Section 2.1, eq. (2.2) | Spectral Galerkin space $V_N$, fractional Sobolev norms $\|\cdot\|_\theta$, dual pairing ${}_1\langle \cdot, \cdot \rangle_{-1}$, and Poincaré inequality $\|\nabla x\|^2 \ge \lambda_1 \|x\|^2$ | `GalerkinSpace`, `galerkinFun`, `sobolevNorm`, `gradNorm`, `sobolevDualPairing`, `poincare_ineq` | `Defs.lean` |
| Section 2.1, Assumption 2.1, eqs. (2.5)--(2.7) | One-sided Lipschitz (2.5), coercivity (2.6), and polynomial growth (2.7) conditions on $f$ (with continuity guard) | `HasOneSidedLipschitz`, `HasDriftCoercivity`, `HasPolynomialGrowth`, `DriftAssumption` | `Defs.lean` |
| Section 2.1, eqs. (2.8)--(2.10) | Nemytskii drift operator $F$, Galerkin projection $\mathcal{P}_N F$, monotonicity (2.9), and coercivity (2.10) | `nemytskiiDrift`, `projNemytskiiDrift`, `sobolevDualPairing_sub_projNemytskiiDrift_le`, `sobolevDualPairing_projNemytskiiDrift_le` | `Defs.lean` |
| Section 2.1, Assumption 2.2, eqs. (2.11)--(2.12) | Nonvanishing bounded diffusion $g$, Nemytskii diffusion $G$, and positive definiteness of $[\mathcal{P}_N G(x)][\mathcal{P}_N G(x)]^\top$ | `HasBoundedDiffusion`, `HasNonzeroBoundedDiffusion`, `DiffusionAssumption`, `nemytskiiDiffusion`, `galerkinDiffusionCov`, `galerkinDiffusionCov_diag_le`, `posDef_galerkinDiffusionCov` | `Defs.lean` |
| Section 2.1, Remark 2.1 | Verification of Assumption 2.1 for the cubic Allen--Cahn drift $f_\epsilon(\xi) = \epsilon^{-2}(\xi - \xi^3)$ with $q = 3$, $K_1 = \epsilon^{-2}$, and arbitrary $K_2 \in \mathbb{R}$ | `allenCahnDrift`, `hasOneSidedLipschitz_allenCahnDrift`, `hasDriftCoercivity_allenCahnDrift`, `hasPolynomialGrowth_allenCahnDrift`, `driftAssumption_allenCahnDrift` | `Ergodicity.lean` |
| Section 2.2, eqs. (2.14)--(2.19), Lemma 2.1 | Implicit operator $\hat F(x) = x - \tau \Delta_N x - \tau \mathcal{P}_N F(x)$, lower Lipschitz bound (2.18), open ball inclusion (2.19), open injection / homeomorphism, unique solvability of (DIEG), discontinuous-drift counterexample, and mild expansions (2.14)--(2.15) | `galerkinLaplacian`, `diegSemigroup`, `implicitDriftOp`, `inner_sub_implicitDriftOp_ge`, `norm_sub_implicitDriftOp_ge`, `bijective_implicitDriftOp`, `ball_subset_image_div_implicitDriftOp`, `isOpenMap_implicitDriftOp`, `implicitDriftHomeomorph`, `existsUnique_dieg_step`, `lemma2_1_counterexample_discontinuous_drift`, `dieg_step_iff_mild_step`, `dieg_iterated_mild_sum` | `Defs.lean`, `Solvability.lean` |
| Section 2.3, eqs. (2.20)--(2.21) | Transition probability kernel $P$, Markov semigroup $P_n$, invariant probability measures, and $L^2(\mu)$ Cesàro ergodicity characterization | `diegStepGaussian`, `diegTransitionKernel`, `diegMarkovSemigroup`, `IsInvariantProbMeasure`, `HasCesaroL2ErgodicLimit`, `IsErgodicInvariantMeasure`, `IsUniquelyErgodicKernel`, `IsErgodicInvariantMeasure.hasCesaroL2ErgodicLimit`, `IsUniquelyErgodicKernel.hasCesaroL2ErgodicLimit`, `isErgodicInvariantMeasure_iff_hasCesaroL2ErgodicLimit` | `Solvability.lean` |
| Section 3.1, eqs. (3.1)--(3.2), Lemma 3.1 | Discrete stochastic convolution $W^N_j$, conditional Gaussian increments, martingale property, and uniform fractional Sobolev / $L^q(0, 1)$ moment bounds $\sup_{N,j} \mathbb{E}[\|W^N_j\|_\beta^p] < \infty$ for $\beta \in [0, 1/2)$ | `discreteStochConv`, `stochConvModeProcess`, `IsCondGaussianNoise`, `stochConvUniformConst`, `condExp_coord_noise_eq_zero`, `martingale_stochConvModeProcess`, `integral_sobolevNormSq_discreteStochConv_le`, `uniform_moment_bound_discreteStochConv`, `integral_spatialLqNormPow_discreteStochConv_le` | `StochConv.lean` |
| Section 3.1, eqs. (3.3)--(3.4), Proposition 3.1 & Remark 3.1 | Shifted auxiliary equation (3.4) for $Y^N_j = X^N_j - W^N_j$, $L^2(\mu)$ integrability of iterates, uniform and literal factor-1 Lyapunov bounds (3.3), Markov-kernel drift bounds, and unconditional canonical Markov-chain Lyapunov bound | `transformedProcess`, `transformedProcess_step`, `memLp_dieg_iterates`, `integrable_norm_sq_dieg_iterates`, `dieg_lyapunov_moment_bound`, `dieg_lyapunov_moment_bound_exists`, `lyapunovFun`, `dieg_one_step_lyapunov_drift`, `lintegral_norm_sq_diegTransitionKernel_le`, `lintegral_norm_sq_diegTransitionKernel_pow_le`, `lintegral_norm_sq_diegTransitionKernel_pow_bind_le`, `hasCondGaussianNoise_diegMarkovChain`, `diegMarkovChain_lyapunov_moment_bound` | `Lyapunov.lean`, `Ergodicity.lean`, `MarkovChain.lean` |
| Section 3.2, eq. (3.5), Proposition 3.2 | Gaussian pushforward transition representation, equivalence of transition kernels, and uniqueness of the invariant probability measure | `diegTransitionKernel_apply_measurableSet`, `isRegularKernel_diegTransitionKernel`, `atMostOne_invariant_probMeasure_diegTransitionKernel` | `Solvability.lean`, `Ergodicity.lean` |
| Section 3.2, Theorem 3.1 | Existence (via Feller continuity, Krylov--Bogoliubov, and Prokhorov tightness), uniqueness, and $L^2(\mu)$ Cesàro ergodic convergence of the DIEG scheme for general SPDEs | `isFellerKernel_diegTransitionKernel`, `exists_isInvariantProbMeasure_diegTransitionKernel`, `dieg_uniquely_ergodic`, `dieg_hasCesaroL2ErgodicLimit` | `Ergodicity.lean` |
| Section 3.2, Theorem 3.2 & Section 4 | Unique ergodicity and $L^2(\mu)$ Cesàro convergence for 1D stochastic Allen--Cahn under $(\epsilon^{-2} - \lambda_1)\tau < 1$, plus Section 4 benchmark initial data, test observables, and Lyapunov moment instantiation | `allenCahn_dieg_uniquely_ergodic`, `allenCahn_dieg_hasCesaroL2ErgodicLimit`, `benchmarkDiffusion`, `diffusionAssumption_benchmarkDiffusion`, `benchmark_step_cond`, `benchmark_allenCahn_uniquely_ergodic`, `benchmark_allenCahn_hasCesaroL2ErgodicLimit`, `benchmarkInit₁`, `benchmarkInit₂`, `benchmarkInit₃`, `benchmarkTestFun₁`, `benchmarkTestFun₂`, `benchmarkTestFun₃`, `benchmark_allenCahn_testFun_cesaro_limit`, `benchmark_dieg_lyapunov_moment_bound` | `Ergodicity.lean`, `MarkovChain.lean` |

## Formalization Notes

- **Continuity of the drift $f$ in Assumption 2.1 and Lemma 2.1** (`24.12.2.tex:232--241`,
  `24.12.2.tex:331--364`): In `24.12.2.tex`, Assumption 2.1 lists the one-sided Lipschitz (2.5),
  coercivity (2.6), and polynomial growth (2.7) inequalities without explicitly stating that $f$ is
  continuous, whereas the proof of Lemma 2.1 invokes Stuart--Humphries `[SH96, Theorem C.2]`
  (`24.12.2.tex:346`), which requires continuity of the monotone operator $\hat F$. Continuity of
  $f$ is mathematically indispensable for Lemma 2.1: the discontinuous monotone drift
  $f(\xi) = -\mathrm{sgn}(\xi)$ satisfies (2.5)--(2.7) with $K_1 = K_2 = K_3 = K_4 = 0$,
  $K_5 = 1$, $q = 1$, and $(K_1 - \lambda_1)\tau < 1$ for $\tau = 1/2$, yet $\hat F$ on $V_1$
  misses $(-\tau I_0, 0) \cup (0, \tau I_0)$ (where $I_0 = \int_0^1 e_1(\xi)\,\mathrm{d}\xi > 0$)
  and therefore fails to be surjective or an open map. This counterexample is formalized under
  standard Lean axioms in `lemma2_1_counterexample_discontinuous_drift` (`Solvability.lean`), while
  `DriftAssumption` (`Defs.lean`), the Nemytskii pairing bounds (`Defs.lean`), and the Lemma 2.1
  solvability and open-mapping theorems (`Solvability.lean`) include the sharp `Continuous f`
  hypothesis. (Note that the Allen--Cahn cubic drift $f_\epsilon(\xi) = \epsilon^{-2}(\xi - \xi^3)$
  in Remark 2.1 and Theorem 3.2 is smooth and satisfies `Continuous` unconditionally via
  `continuous_allenCahnDrift`.)
- **Discrete-time conditional Gaussian noise model** (`24.12.2.tex:192--197`, `24.12.2.tex:296--303`):
  Rather than constructing a continuous-time $H$-valued cylindrical Wiener process $W(t, \xi)$, the
  projected noise increments $\eta_j = \mathcal{P}_N G(X^N_j)\delta_j W$ in (DIEG) are modeled
  directly via `IsCondGaussianNoise` (`StochConv.lean`) and `diegStepGaussian` (`Solvability.lean`)
  with covariance $\tau [\mathcal{P}_N G(x)][\mathcal{P}_N G(x)]^\top$. The identity between this
  finite-dimensional covariance and the infinite-mode Hilbert--Schmidt series
  $\sum_{m=0}^\infty \langle v, G(x)e_m\rangle^2$ is proved via Parseval's identity in
  `hasSum_sq_inner_nemytskiiDiffusion` (`Defs.lean`), and `IsCondGaussianNoise` is realized
  unconditionally on the canonical Ionescu--Tulcea Markov chain path law
  `markovChainLaw ν₀ (diegTransitionKernel ...)` in `hasCondGaussianNoise_diegMarkovChain`
  (`MarkovChain.lean`).
- **Galerkin subspace domain and Cesàro index convention**: Preliminary inequalities (2.2), (2.9),
  and (2.10) (`poincare_ineq`, `sobolevDualPairing_sub_projNemytskiiDrift_le`,
  `sobolevDualPairing_projNemytskiiDrift_le` in `Defs.lean`) are stated directly on the spectral
  Galerkin subspace `GalerkinSpace N` ($V_N$) where they are consumed by the DIEG scheme, and
  `kernelCesaroAvg` (`Solvability.lean`) averages over $0 \le n < m$ (dividing by $m$), which is
  asymptotically equivalent in $L^2(\mu)$ to the $(m + 1)$-term average
  $\frac{1}{m}\sum_{n=0}^m P_n\phi$ in (2.21) (`24.12.2.tex:390`).
- **Direct estimates in Lemma 3.1 and Proposition 3.1** (`24.12.2.tex:448--449`,
  `24.12.2.tex:490--512`): In the proof of Lemma 3.1, `sum_inv_one_add_mul_dirichletEigenvalue_sq_le`
  (`StochConv.lean`) proves the exact finite-horizon geometric sum bound
  $\sum_{k=0}^{j-1}(1 + \tau\lambda_n)^{-2(j-k)} \le (2\tau\lambda_n)^{-1}$ directly for all
  $\tau > 0$ (bypassing the unscaled denominator $[\tau\lambda_n(\lambda_n+2)]^{-1}$ written at
  `24.12.2.tex:449`). In Proposition 3.1, `24.12.2.tex:493` bounds
  $2\langle Y^N_{j+1}, F(X^N_{j+1}) - F(W^N_{j+1})\rangle \le 2 K_2 \|Y^N_{j+1}\|^2$ (invoking
  coercivity constant $K_2$ on a difference rather than one-sided Lipschitz constant $K_1$); the
  formalization instead proves the direct shifted coercivity bound `two_mul_drift_shifted_le`
  (`Lyapunov.lean`) from (2.6) and (2.7), establishing both the $\tau$-uniform geometric decay bound
  and the literal factor-1 exponential bound (3.3) across all $q \ge 1$ and $\tau > 0$.

