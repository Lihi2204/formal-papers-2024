# Long Sequence Decoder Network for Mobile Sensing (`arXiv:2407.10338v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

`sorry`-free Lean 4 formalization of the mathematical theory, state-space and Butterworth filter constructions, dynamical systems, and SHRED-rS4D neural sensing architecture in Jiazhong Mei and J. Nathan Kutz, *Long Sequence Decoder Network for Mobile Sensing* (`arXiv:2407.10338v1`).

All definitions and proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

This formalization covers all mathematical definitions, algebraic and analytical derivations, stability and $H_2$ noise-sensitivity proofs, physical PDE/sensor kinematics (Double Gyre and 2D periodic Kolmogorov flow), temporal causality and single-step disturbance response bounds, warmup-windowed MSE/RMSE formulas, and benchmark discretization/setup parameters present in the compiled manuscript (`main.tex` through `\end{document}`, excluding commented draft sections).

Empirical ML experiments—gradient training runs, loss convergence curves, learned parameter histograms, and empirical test RMSE comparisons in Tables I–III and Figures 2–13—are computational experiments rather than deductive mathematical theorems and lie outside the deductive scope of this formalization.

## Section-to-Module Map

| Paper section (the source archive) | Lean module | Summary of formalized content |
|:--- |:--- |:--- |
| §2.1 State Space Models and S4 (`2-method.tex`) | `Papers/arxiv_2407_10338/StateSpace.lean` | Continuous-time LTI SSMs, variation of constants (`IsSSMSolution`), HiPPO-LegS matrix, NPLR/DPLR forms, characteristic polynomial and Hurwitz spectrum, $O(CHN) + O(CH^2)$ parameter count |
| §2.2 S4D (`2-method.tex`) | `Papers/arxiv_2407_10338/StateSpace.lean`, `Papers/arxiv_2407_10338/DiscreteS4D.lean` | Discrete S4D kernel, Vandermonde representation & identifiability, S4D-Inv & S4D-Lin eigenvalues, ZOH discretization stability |
| §2.3 Robust S4D and S4D-BW layer (`2-method.tex`) | `Papers/arxiv_2407_10338/ButterworthFilter.lean`, `Papers/arxiv_2407_10338/DiscreteS4D.lean`, `Papers/arxiv_2407_10338/RobustS4D.lean` | $N$-th order Butterworth transfer function, pole geometry, maximal passband flatness & stopband roll-off, diagonal S4D-BW partial-fraction realization, ZOH cutoff scaling, real impulse response under conjugate symmetry, `Matrix.controlTrajectory` recurrence equivalence, rS4D cascade transfer function |
| §2.4 SHRED-rS4D for Mobile Sensors (`2-method.tex`) | `Papers/arxiv_2407_10338/DiscreteS4D.lean`, `Papers/arxiv_2407_10338/RobustS4D.lean` | Multi-feature `S4DLayer` blocks (`butterworthBW`, `s4dLin`), `SHREDRS4DArchitecture`, recurrent rollout equivalence, strict temporal causality, single-step disturbance Lipschitz bounds, warmup-windowed MSE/RMSE |
| §3.1 Double Gyre (`3-results.tex`) | `Papers/arxiv_2407_10338/DoubleGyre.lean`, `Papers/arxiv_2407_10338/RobustS4D.lean` | Stream function, Hamiltonian velocity, classical incompressibility, vorticity $\zeta = \Delta \psi$, passive mobile sensor trajectories, frequency-domain $H_2$ norm & strict reduction via S4D-BW, standardization/normalization, grid & schedule constants, and two compiled-source discrepancy counterexamples |
| §3.2 Sea Surface Temperature (`3-results.tex`) | `Papers/arxiv_2407_10338/RobustS4D.lean` | HYCOM SST spatial grid ($134 \times 300$), $1000$-day horizon, and single-day terminal MSE reduction |
| §3.3 Kolmogorov Flow (`3-results.tex`) | `Papers/arxiv_2407_10338/KolmogorovFlow.lean`, `Papers/arxiv_2407_10338/RobustS4D.lean` | Doubly periodic 2D Navier–Stokes flow (`IsClassicalNavierStokesOn`), sinusoidal forcing, exact laminar shear flow, vorticity conservation along passive sensor paths, sharpness witnesses, discretization constants & MSE |
| §3.4 Detonation Wave (`3-results.tex`) | `Papers/arxiv_2407_10338/RobustS4D.lean` | Simulated TNT detonation density suite and step-count/horizon consistency |
| Cross-section Integration (`2-method.tex`, `3-results.tex`) | `Papers/arxiv_2407_10338.lean`, `Papers/arxiv_2407_10338/RobustS4D.lean` | Top-level re-export umbrella and end-to-end joint intended-domain non-vacuity witness (`exists_shred_rs4d_intended_domain_witness`) |

## Formalization Notes

All items below concern the compiled LaTeX source of Jiazhong Mei and J. Nathan Kutz, *Long Sequence Decoder Network for Mobile Sensing* (`arXiv:2407.10338v1`, the source archive).

### 1. Sign of the second velocity component in Eq. (10) (`3-results.tex`, Section 3.1, line 47)

- **Compiled statement (`arXiv:2407.10338v1`)**: Eq. (10) in `3-results.tex` (lines 45–48) states
  $$\mathbf{v}(x, y, t) = \begin{bmatrix} -\frac{\partial \psi}{\partial y} \\ \frac{\partial \psi}{\partial x} \end{bmatrix} = \begin{bmatrix} -\pi A \sin(\pi f(x, t)) \cos(\pi y) \\ -\pi A \cos(\pi f(x, t)) \sin(\pi y) \frac{df}{dx} \end{bmatrix},$$
  where $\psi(x, y, t) = A \sin(\pi f(x, t)) \sin(\pi y)$ (Eq. (9), line 35).
- **Note**: Evaluating $+\frac{\partial \psi}{\partial x}$ gives $+\pi A \cos(\pi f(x, t)) \sin(\pi y) \frac{\partial f}{\partial x}$; the explicit vector on line 47 carries an extra leading minus sign, negating the vertical velocity component and breaking incompressibility ($\nabla \cdot \mathbf{v} \ne 0$).
- **Lean counterexamples**: [`MobileSensing.erratum_doubleGyreVelocityPrinted_ne_streamDeriv`](Papers/arxiv_2407_10338/DoubleGyre.lean) and [`MobileSensing.erratum_doubleGyreVelocityPrinted_not_divergenceFree`](Papers/arxiv_2407_10338/DoubleGyre.lean) verify on the paper parameters $(A, \omega, \varepsilon) = (1/2, 2\pi, 1/4)$ at $t = 0$ that `doubleGyreVelocityPrinted` at $(0, 1/2) \in [0, 2] \times [0, 1]$ evaluates to $-\pi / 2 \ne \partial_x \psi = +\pi / 2$, and at $(0, 0) \in [0, 2] \times [0, 1]$ has pointwise divergence $-\pi^2 \ne 0$, failing `TauCeti.PDE.IsClassicalDivergenceFreeOn` on both $\mathbb{R}^2$ and $[0, 2] \times [0, 1]$.
- **Formalization**: Defining the second velocity component as $+\frac{\partial \psi}{\partial x}$ (`MobileSensing.doubleGyreVelocity`) restores exact Hamiltonian structure and classical incompressibility everywhere on $\mathbb{R}^2$ (`MobileSensing.isClassicalDivergenceFreeOn_doubleGyreVelocity`).

### 2. Maximum velocity bound for $\varepsilon = 0.25$ (`3-results.tex`, Section 3.1, line 39)

- **Compiled statement (`arXiv:2407.10338v1`)**: Line 39 of `3-results.tex` takes $(A, \omega, \varepsilon) = (0.5, 2\pi, 0.25)$ on $[0, 2] \times [0, 1]$ and states that the flow has period $1$ and a maximum velocity magnitude of $\pi A \approx 1.57$.
- **Note**: The uniform bound $\|\mathbf{v}\| \le \pi A$ holds for the autonomous gyre $\varepsilon = 0$ (`f(x, t) = x`, $\partial_x f = 1$). When $\varepsilon = 0.25$, $\partial_x f(x, t) = 1 + 2\varepsilon \sin(\omega t)(x - 1)$ attains $1 + 2\varepsilon = 3/2$ at $(x, t) = (2, 1/4)$, increasing the vertical component magnitude above $\pi A$.
- **Lean counterexample**: [`MobileSensing.erratum_paperDoubleGyre_speed_gt_pi_mul_A`](Papers/arxiv_2407_10338/DoubleGyre.lean) verifies that for the paper's exact parameters $(1/2, 2\pi, 1/4)$, at $q = (2, 1/2) \in [0, 2] \times [0, 1]$ and $t = 1/4$, one has $f(2, 1/4) = 2$, $\partial_x f(2, 1/4) = 3/2$, and $\|\mathbf{v}(2, 1/2, 1/4)\| = \frac{3}{2} \pi A > \pi A$.
- **Formalization**: [`MobileSensing.norm_doubleGyreVelocity_le_of_eps_zero`](Papers/arxiv_2407_10338/DoubleGyre.lean) proves the exact bound $\|\mathbf{v}\| \le \pi |A|$ when $\varepsilon = 0$, and [`MobileSensing.norm_doubleGyreVelocity_paper_le_on_domain`](Papers/arxiv_2407_10338/DoubleGyre.lean) proves the sharp bound $\|\mathbf{v}(q, t)\| \le (1 + 2|\varepsilon|) \pi |A|$ (specifically $\frac{3}{2}\pi A$ for the paper parameters) over $[0, 2] \times [0, 1]$.

## Source & Attribution

- **Title**: Long Sequence Decoder Network for Mobile Sensing
- **Authors**: Jiazhong Mei, J. Nathan Kutz
- **Source**: [https://arxiv.org/abs/2407.10338](https://arxiv.org/abs/2407.10338) (`arXiv:2407.10338v1`)
- **Copyright / Dedication**: Public domain dedication by the authors under CC0 1.0 Universal (`SOURCE_LICENSE.txt`).
- **License**: CC0 1.0 Universal ([https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/), legal code: [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Warranty Disclaimer**: The underlying source work and this formalization are provided as-is without warranties of any kind (see Section 4(b) of the CC0 1.0 legal code).
- **Modification Notice**: The Lean 4 modules in `Papers/arxiv_2407_10338/` and `Papers/arxiv_2407_10338.lean`, together with `README.md`, are an AI-generated formalization adapted from the `arXiv:2407.10338v1` LaTeX preprint.
- **Non-Endorsement**: No endorsement by the original authors or affiliated institutions is expressed or implied.
