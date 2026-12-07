# Are Two Hidden Layers Still Enough for the Physics-Informed Neural Networks? (`arXiv:2412.19235v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Vasiliy A. Es'kin, Alexey O. Malkhanov, and Mikhail E. Smorkalov
- **Title**: *Are Two Hidden Layers Still Enough for the Physics-Informed Neural Networks?*
- **Source**: `arXiv:2412.19235v1` (*Journal of Computational Physics*, 2025, DOI `10.1016/j.jcp.2025.114085`; `Eskin_tinyPINN_2024_arxiv.tex`)
- **Axioms**: Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`s and zero custom axioms.

## Formalization Notes

The notes below record four minor statement discrepancies identified while formalizing
Vasiliy A. Es'kin, Alexey O. Malkhanov, and Mikhail E. Smorkalov, *Are Two Hidden Layers Still
Enough for the Physics-Informed Neural Networks?* (`arXiv:2412.19235v1`,
`Eskin_tinyPINN_2024_arxiv.tex`), together with the corresponding
Lean counterexamples and amended statements.

---

### 1. Missing $1 / (2 K)$ Factor in the Final Equality of Gradient Normalization GN2

- **Compiled source location (`arXiv:2412.19235v1`)**: Section 3.3 (*Gradient Normalization*),
  `Eskin_tinyPINN_2024_arxiv.tex`, lines 895–902 (around Eq. (34)).
- **Note**: Line 895 defines the componentwise GN2 target weight for component
  $p \in \{1, \dots, K\}$ by
  $$\hat{\lambda}_r^p = \frac{\sum_{k=1}^K \left(\beta^k \|\nabla_{\bm\theta} \mathcal{L}_{ic}^k({\bm\theta})\| + \|\nabla_{\bm\theta} \mathcal{L}_r^k({\bm\theta})\|\right)}{2 K \left(\beta^p \|\nabla_{\bm\theta} \mathcal{L}_{ic}^p({\bm\theta})\| + \|\nabla_{\bm\theta} \mathcal{L}_r^p({\bm\theta})\|\right)},$$
  and lines 900–901 state that
  $$\hat{\lambda}_r^1 G_1 = \dots = \hat{\lambda}_r^K G_K = \sum_{k=1}^K G_k, \qquad G_k := \beta^k \|\nabla_{\bm\theta} \mathcal{L}_{ic}^k({\bm\theta})\| + \|\nabla_{\bm\theta} \mathcal{L}_r^k({\bm\theta})\|.$$
  Multiplying $\hat{\lambda}_r^p$ by $G_p > 0$ retains the $1 / (2 K)$ factor from the denominator:
  while pairwise component equalization $\hat{\lambda}_r^p G_p = \hat{\lambda}_r^q G_q$ holds,
  each product equals $\frac{1}{2 K} \sum_{k=1}^K G_k$ (so their sum over $p = 1, \dots, K$ equals
  $\frac{1}{2} \sum_{k=1}^K G_k$), which strictly differs from $\sum_{k=1}^K G_k$ whenever
  $K \ge 1$ and $G_k > 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2412_19235.gn2HatR_mul_ne_sum` (`Papers/arxiv_2412_19235/LossWeighting.lean`): proves that for
    every $n \ge 1$ and every `SystemPINN n N` with positive componentwise gradient terms
    `0 < gn2TermGrad β x₀ N_op g pts p Θ`, `gn2HatR ... p Θ * gn2TermGrad ... p Θ ≠ ∑ k, gn2TermGrad ... k Θ`.
  - `Papers.arxiv_2412_19235.gn2_harmonic_counterexample` (`Papers/arxiv_2412_19235/LossWeighting.lean`):
    instantiates a concrete two-component `Real.sigmoid` `SystemPINN 2 1` on the harmonic oscillator
    (`harmonicOp 1 1`, $x_0 = 0$, $g = (1, 0)$) satisfying `0 < gn2TermGrad` on both components and
    refuting equality with the unscaled sum.
- **Formalized statement**: `Papers.arxiv_2412_19235.gn2_balance_repaired`
  (`Papers/arxiv_2412_19235/LossWeighting.lean`) proves exact componentwise equalization
  `gn2HatR ... p Θ * gn2TermGrad ... p Θ = (∑ k, gn2TermGrad ... k Θ) / (2 * n)` and total sum
  `(1 / 2) * ∑ k, gn2TermGrad ... k Θ`.

---

### 2. Peak Location of the Difference-of-Sigmoids Window Activation in Suggestion 9

- **Compiled source location (`arXiv:2412.19235v1`)**: Section 4.3 (*Generalization*, Suggestion 9,
  item 2), `Eskin_tinyPINN_2024_arxiv.tex`, line 1607.
- **Note**: For the parameter-branch activation
  $\psi_{\Delta\zeta}(x) = \sigma(x) - \sigma(x - 2\Delta\zeta)$ ($\Delta\zeta > 0$), line 1607
  states: *"The maximum of this activation function is achieved when $x = 2\Delta\zeta$."* Because
  $\sigma'(-z) = \sigma'(z)$ is strictly decreasing on $[0, \infty)$, $\psi_{\Delta\zeta}$ is
  symmetric around $x = \Delta\zeta$ ($\psi_{\Delta\zeta}(\Delta\zeta + t) = \psi_{\Delta\zeta}(\Delta\zeta - t)$)
  and achieves its unique global maximum at $x = \Delta\zeta$ rather than $x = 2\Delta\zeta$. Notably,
  the algorithm's hidden-bias formula $b_k^{(1)} = -(2 k - 1)\Delta\zeta$ on lines 1606 and 1636
  evaluates at $q_k = k \Delta q$ to $(2\Delta\zeta / \Delta q)(k \Delta q) - (2 k - 1)\Delta\zeta = \Delta\zeta$,
  so Algorithm 4 itself centers each window neuron at the true peak $x = \Delta\zeta$.
- **Lean counterexamples**:
  - `Papers.arxiv_2412_19235.not_isMaxOn_sigmoidWindow_two_mul` (`Papers/arxiv_2412_19235/GradientFreeInit.lean`)
    and `Real.sigmoidWindow_two_mul_lt`
    (`PaperLib/NumericalAnalysis/NeuralNetwork/SigmoidUniversal.lean`): for every $\Delta\zeta > 0$,
    $\psi_{\Delta\zeta}(2\Delta\zeta) < \psi_{\Delta\zeta}(\Delta\zeta)$, hence $x = 2\Delta\zeta$
    is not a global maximizer of `Real.sigmoidWindow Δζ`.
  - `Papers.arxiv_2412_19235.deriv_sigmoidWindow_two_mul_optimalDeltaZeta`
    (`Papers/arxiv_2412_19235/GradientFreeInit.lean`): at the paper's optimal parameter
    $\Delta\zeta = \ln(2 + \sqrt{3}) / 2$, $\psi_{\Delta\zeta}'(2\Delta\zeta) = -1/12 \ne 0$.
- **Formalized statement**: `Real.isMaxOn_sigmoidWindow_univ_iff`
  (`PaperLib/NumericalAnalysis/NeuralNetwork/SigmoidUniversal.lean`) proves that for every
  $\Delta\zeta > 0$, `IsMaxOn (Real.sigmoidWindow Δζ) Set.univ x ↔ x = Δζ` with peak value
  $2\sigma(\Delta\zeta) - 1 = \tanh(\Delta\zeta / 2)$, and
  `Papers.arxiv_2412_19235.alg4WindowPreact_at_grid_eq_deltaZeta` (`Papers/arxiv_2412_19235/GradientFreeInit.lean`)
  verifies alignment with Algorithm 4's bias formula.

---

### 3. Omitted Frequency Prefactor $\omega$ in $u_2^{\mathrm{ref}}$ of Example 17

- **Compiled source location (`arXiv:2412.19235v1`)**: Section 4.4.1 (*Example 17. Harmonic
  Oscillator*), `Eskin_tinyPINN_2024_arxiv.tex`, lines 1658–1661 (Eqs. (58)–(59)).
- **Note**: For the parameterized harmonic-oscillator initial-value problem
  $$\frac{d u_1}{d t} = u_2, \quad \frac{d u_2}{d t} = -\omega^2 u_1, \quad t \in [0, T], \qquad u_1(0) = 1, \quad u_2(0) = 0$$
  with $T = 12$ and $\omega \in [1, 10]$, line 1661 writes the reference solution as
  $u_1^{\mathrm{ref}} = \cos(\omega t)$, $u_2^{\mathrm{ref}} = -\sin(\omega t)$, carrying over the
  $\omega = 1$ formula from Example 1 without the factor $\omega$ on $u_2^{\mathrm{ref}}$. Since
  $\frac{d}{dt}\cos(\omega t) = -\omega \sin(\omega t)$, the unscaled pair $(\cos(\omega t), -\sin(\omega t))$
  satisfies Eqs. (58)–(59) on $[0, T]$ ($T \ge 0$) only when $\omega \in \{0, 1\}$, and
  has initial second-component residual $\omega^2 - \omega \ne 0$ for every $\omega \in (1, 10]$.
- **Lean counterexamples**:
  - `Papers.arxiv_2412_19235.not_isODESolutionOn_harmonicUnscaledCandidate_of_mem_Icc` and
    `Papers.arxiv_2412_19235.harmonicUnscaledCandidate_counterexample_two`
    (`Papers/arxiv_2412_19235/ODEBenchmarks.lean`): for every $\omega \in [1, 10]$ with
    $\omega \ne 1$ (and concretely at $\omega = 2 \in [1, 10]$, $T = 12$),
    `harmonicUnscaledCandidate ω` fails `IsODESolutionOn (harmonicFreqOp ω) 0 12 (vec2 1 0)` with
    nonzero initial residual $\omega^2 - \omega$.
- **Formalized statement**: `Papers.arxiv_2412_19235.isODESolutionOn_harmonicExact` and
  `Papers.arxiv_2412_19235.eqOn_harmonicExact_of_isODESolutionOn` (`Papers/arxiv_2412_19235/ODEBenchmarks.lean`)
  prove that `harmonicExact ω t = (cos(ω t), -ω sin(ω t))` is the unique classical solution on
  $[0, T]$ for all $T \ge 0$ and $\omega \in \mathbb{R}$.

---

### 4. Sign of the Optional Forward Euler Warm-Start Step in Suggestion 10 and Algorithm 5

- **Compiled source location (`arXiv:2412.19235v1`)**: Section 4.4.4 (*Neuron-by-neuron training*,
  Suggestion 10 item 2 and Algorithm 5), `Eskin_tinyPINN_2024_arxiv.tex`, lines 1805
  and 1824.
- **Note**: Under the paper's standing ODE sign convention
  $\frac{\partial \vec u}{\partial x} + \mathcal{N}[\vec u, x] = 0$ (Eq. (1), line 241, so
  $\frac{\partial \vec u}{\partial x} = -\mathcal{N}[\vec u, x]$), lines 1805 and 1824 write the
  optional explicit Euler warm-start recursion as
  $\hat{\vec u}_k = \hat{\vec u}_{k-1} + \mathcal{N}[\hat{\vec u}_{k-1}, x_{k-1}] \Delta x$ (while
  retaining the minus sign in $W_k^{(2)} = -2 \Delta x \mathcal{N}_l[\hat{\vec u}_k, x_k] / \Delta\zeta$
  on line 1825). Because of the $+$ sign, the normalized one-step difference quotient relative to a
  solution of Eq. (1) converges as $\Delta x \to 0^+$ to $2 \mathcal{N}[\vec g, x_0]$, which
  is nonzero whenever $\mathcal{N}[\vec g, x_0] \ne 0$ (approximating $\frac{d\vec u}{dx} = +\mathcal{N}[\vec u, x]$
  instead of Eq. (1)).
- **Lean counterexamples**:
  - `Papers.arxiv_2412_19235.tendsto_alg5LiteralEulerStep_defect` and
    `Papers.arxiv_2412_19235.tendsto_alg5LiteralEulerStep_harmonic_ne_zero`
    (`Papers/arxiv_2412_19235/GradientFreeInit.lean`): for any solution of Eq. (1) with
    $\mathcal{N}[\vec g, x_0] \ne 0$ — and concretely for the harmonic oscillator
    (`harmonicOp 1 1`, $g = (1, 0)$) — the normalized one-step truncation error of
    `alg5LiteralEulerStep` converges as $\Delta x \to 0^+$ to $2 \mathcal{N}[\vec g, x_0] = (0, 2) \ne 0$.
- **Formalized statement**: `Papers.arxiv_2412_19235.tendsto_repairedEulerStep_defect_zero` and
  `Papers.arxiv_2412_19235.norm_iterate_repairedEulerStep_sub_le`
  (`Papers/arxiv_2412_19235/GradientFreeInit.lean`) prove first-order local consistency and the
  discrete Grönwall global multi-step error bound for the sign-consistent update
  $\hat{\vec u}_k = \hat{\vec u}_{k-1} - \Delta x \, \mathcal{N}[\hat{\vec u}_{k-1}, x_{k-1}]$
  (`repairedEulerStep`).

## Source & Attribution

- **Title**: *Are Two Hidden Layers Still Enough for the Physics-Informed Neural Networks?*
- **Author(s)**: Vasiliy A. Es'kin, Alexey O. Malkhanov, Mikhail E. Smorkalov
- **Copyright**: Copyright © 2024 Vasiliy A. Es'kin, Alexey O. Malkhanov, Mikhail E. Smorkalov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.19235 (`arXiv:2412.19235`); DOI: https://doi.org/10.1016/j.jcp.2025.114085; https://www.sciencedirect.com/science/article/abs/pii/S0021999125003687 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This directory formalizes the mathematical formulations, neural network architectures, initialization and training schemes, analytical ODE/PDE benchmarks, and evaluation metrics of `arXiv:2412.19235v1` in Lean 4:

- **Included mathematical content**: single-hidden-layer logistic-sigmoid PINNs and separable physics-informed neural networks (SPINNs); 1D, multivariate Cybenko, and separable SPINN universal approximation theorems; Algorithms 1–5 (grid-aligned Glorot initialization, strictly deterministic Euler-slope initialization, physics-informed data-driven initialization, parametric SPINN least-squares window initialization, and gradient-free neuron-by-neuron fitting); all five Section 3 training modifications (right-hand side `stop_gradient` detaching, $\delta$-causal weighting, gradient normalization GN1 and GN2, second-derivative $D^2$ weighting, and PSBW / relative-residual exponential moving-average schemes); the analytical formulations, exact solutions, coordinate/scaling equivalences, invariants, and uniqueness/dissipation theorems for all six ODE benchmarks and both 2D spacetime PDE benchmarks (Examples 1–23); and the Appendix A–B discrete relative $\ell^2$ accuracy and generalization metrics.
- **Empirical material outside formal theorem scope**: empirical CPU/GPU wall-clock runtimes, Adam and L-BFGS optimizer iteration counts, and numerical error tables/plots generated via PyTorch, `scipy.integrate.odeint`, and `Chebfun` in the experimental subsections.

Four minor mathematical statement discrepancies in `arXiv:2412.19235v1` (along with compiling Lean counterexamples on genuine carriers and sharp amended theorems) are recorded in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section / Appendix | Source Labels & Equations | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |:--- |
| **Reusable Foundations** (§1, §2, §4.1, §4.3, §5.1) | Sigmoid derivatives, Cybenko & SPINN universal approximation | `PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal` | Exact derivatives $\sigma', \sigma'', \sigma'''$ and root $\lvert x\rvert = \ln(2 + \sqrt{3})$ (`Real.iteratedDeriv_three_sigmoid_eq_zero_iff`); unimodal bump $\psi_\delta(x) = \sigma(x) - \sigma(x - 2\delta)$ peaking uniquely at $x = \delta$ (`Real.isMaxOn_sigmoidWindow_univ_iff`); 1D, multivariate Cybenko, and rank-$r$ `SeparableANN` universal approximation theorems |
| **ODE Benchmark Problems** (§2.1, §2.2, §3.5, §4.2, §4.4) | Eqs. (1)–(2), (7), (9)–(13), (17)–(20), (38)–(40), (54), (58)–(59) | `Papers.arxiv_2412_19235.ODEBenchmarks` | General ODE IVP residual & `pinnLoss` optimality; exact analytical solutions & global uniqueness for Harmonic Oscillator, Charged Sphere ($1/r$), Charged Plane ($\Omega x$), and Exponential Growth ($e^t$); light-cone $\xi \leftrightarrow t$ and $\varepsilon$-rescaling equivalences for Relativistic Slingshot; divergence $-(\tilde{\sigma} + 1 + \beta) = -41/3$, $\mathbb{Z}/2$-symmetry, equilibria, and Lyapunov trapping ellipsoid for Lorenz system |
| **Shared PINN & SPINN Carriers** (§2, §3.2, §4.1, §4.3, §5.1) | Eqs. (3)–(8), (14), (22)–(26), (51), (56)–(57), (60)–(61) | `Papers.arxiv_2412_19235.Defs` | `SingleHiddenPINN`, `SystemPINN`, Euclidean parameter spaces `ParamSpace`, `OutParamSpace`, `SystemParamSpace`, affine output-layer operators `evalOutCLM`/`derivOutCLM`, composite & componentwise PINN losses, `optimalDeltaZeta`, `alg1Init`, `alg2InitComponent`, `WindowNet`, `ParametricSPINN`, and `SeparablePINN2D` |
| **Section 2: Deterministic Initialization** | Suggestions 1–3, Algorithm 1, Eqs. (14)–(16), Algorithm 2 | `Papers.arxiv_2412_19235.DeterministicInit` | Trajectory universal approximation (`exists_systemPINN_approx_Icc`); hidden-neuron derivative unique peak at $x_{k+1}$ (`isMaxOn_deriv_alg1HiddenNeuron_univ_iff`); Glorot uniform density, zero mean, and $2/(N+1)$ variance (`integral_glorotUniform_variance`); resonant derivative approximation, geometric tail bound (`abs_deriv_eval_sub_resonantDerivTerm_le`), exact single-neuron slope matching (`resonantDerivTerm_alg2InitComponent_eq`), and Harmonic Oscillator / Charged Sphere instantiations |
| **Section 3: Loss Weighting & Training Modifications** | Suggestions 4–6, Eqs. (21)–(37), (41)–(46) | `Papers.arxiv_2412_19235.LossWeighting` | Anchored `detachedResidualLoss`, stop-gradient Fréchet derivative, and global output-layer convexity (`convexOn_detachedResidualLoss_withOutParam`); $\delta$-causal weights & zero-loss preservation (`causalCompResidualLoss_eq_zero_iff`); GN1 balance (`gn1_balance`) and repaired GN2 balance (`gn2_balance_repaired`); $D^2$ residual weighting; PSBW & RR exponential moving-average closed forms and exact scale invariance |
| **Section 4 & Appendices A–B: Gradient-Free Methods & Metrics** | Suggestions 7–10, Eqs. (47)–(57), Algorithms 3–5, Appendices A–B | `Papers.arxiv_2412_19235.GradientFreeInit` | PIDD initialization with exact initial condition `systemICLoss = 0`, inflection optimality $\Delta\zeta = \ln(2 + \sqrt{3})/2$, integer Lucas sequence giving $\sigma'(2\Delta\zeta) = 1/6$ and $\lvert\kappa_{10} - 0.75934\rvert < 10^{-5}$; Algorithm 4 least-squares optimality, cardinal interpolation, and uniform-grid invertibility (`isUnit_alg4UniformMatrix_of_log_three_lt`); NbN Euler warm-start Grönwall convergence, sequential Gauss–Seidel sweep (`nbnSweep`, `nbnSweepIter`), fixed-point equivalence with synchronous `nbnStep` (`nbnSweep_isFixedPt_iff`), and short-window Banach contraction (`existsUnique_fixedPt_and_tendsto_nbnSweepIter`, `existsUnique_fixedPt_and_tendsto_nbnIter`); relative $\ell^2$ error $\epsilon$ and generalization metric $\mu$ |
| **Section 5: 2D SPINN & PDE Benchmarks** | Suggestion 11, Eqs. (60)–(63), Examples 21–23 | `Papers.arxiv_2412_19235.SeparablePDE` | 2D SPINN matrix evaluation $U = V W^{\mathsf{T}}$ (`spinnGridEval_eq_mulTranspose`) and rectangle universal approximation (`exists_separablePINN2D_approx_Icc`); deterministic & PIDD Allen–Cahn weight initializations; Ginzburg–Landau free-energy dissipation $\frac{d}{dt}\mathcal{E}[u(t)] = -\int_{-1}^1 (\partial_t u)^2\,dx \le 0$ (`allenCahnEnergy_dissipation`); exact rank-$2$ advection solution $\sin(x - ct)$, $L^2([0, 2\pi])$ conservation, and global uniqueness (`eqOn_advectionExact_of_isAdvectionIBVPSol`) |
