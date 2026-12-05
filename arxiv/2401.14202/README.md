# Dynamic Image Reconstruction in MPI with RESESOP-Kaczmarz (`arXiv:2401.14202`)

Formalization in Lean 4 of the mathematical forward models, motion-as-model-inexactness
reformulation, data-driven uncertainty estimators, and Regularized Sequential Subspace Optimization
with Kaczmarz updates (RESESOP-Kaczmarz) from Marius Nitzsche and Bernadette N. Hahn, *Dynamic image
reconstruction in MPI with RESESOP-Kaczmarz* (`arXiv:2401.14202`).

## Formalization Notes

### 1. Stripe Center Parameter $\alpha_{n,j}$ in Algorithm 1 (Section 2.2)

- **Source location**: Section 2.2, Algorithm 1.
- **Note**: Algorithm 1 defines the stripes $H(u_{n,j}, \alpha_{n,j}, \xi_{n,j})$ with
  center parameter
  $$\alpha_{n,j} = \langle u_{n,j}, c_{(n)} \rangle,$$
  evaluating the inner product against the current iterate $c_{(n)}$ rather than the historical
  iterate $c_{(j)}$ with squared-residual offset:
  $$\alpha_{n,j} = \langle r_{(j)}, v_{[j]}^\delta \rangle = \langle u_{n,j}, c_{(j)} \rangle - \|r_{(j)}\|^2, \qquad r_{(j)} := A_{[j]}^\eta c_{(j)} - v_{[j]}^\delta,$$
  as stated earlier in Section 2.2 ($\alpha_n = \langle B f_{(n)} - g, g \rangle$ for
  $u_n = B^*(B f_{(n)} - g)$) and in Blanke, Wald, and Schuster (2020).
- **Consequence**: Because $\xi_{n,j} = (\eta_{[j]}\rho + \delta_{[j]})\|r_{(j)}\| \ge 0$, setting
  $\alpha_{n,j} = \langle u_{n,j}, c_{(n)} \rangle$ gives
  $|\langle u_{n,j}, c_{(n)} \rangle - \alpha_{n,j}| = 0 \le \xi_{n,j}$ for every $j \in J_n$.
  Hence $c_{(n)} \in H_{(n)}^{\eta,\delta} = \bigcap_{j \in J_n} H(u_{n,j}, \alpha_{n,j}, \xi_{n,j})$
  on every step $n$, so the metric projection $c_{(n+1)} = P_{H_{(n)}^{\eta,\delta}}(c_{(n)}) = c_{(n)}$
  leaves the iterate unchanged at $c_{(0)}$ regardless of the residual norm.
- **Formalization**:
  - `Papers.arxiv_2401_14202.rawAlg1Step_eq_self` and
    `Papers.arxiv_2401_14202.rawAlg1_stalls_while_resesop_advances` in
    [`Papers/arxiv_2401_14202/DynamicResesop.lean`](Papers/arxiv_2401_14202/DynamicResesop.lean)
    prove that the literal formula stalls at $c_{(0)} = 0$ on $A = \mathrm{id}$,
    $v = v^\delta = 1$, $\eta = 0$, $\delta = 1/4$, $\rho = 1$, $\tau = 1.001$, whereas using
    $\alpha_{n,j} = \langle r_{(j)}, v_{[j]}^\delta \rangle$ advances immediately to
    $c_{(1)} = 3/4$.
  - `Papers.arxiv_2401_14202.dynamicMpiResesop_finite_termination` and
    `Papers.arxiv_2401_14202.dynamicMpiResesop_exact_convergence` establish global convergence and
    finite-step termination using the standard RESESOP stripe center.

### 2. Notation Alignment in Algorithm 1 (Section 2.2)

- **Source location**: Section 2.2, Algorithm 1.
- **Note**: Algorithm 1 writes $A_{[n]}$ for the inexact forward operator $A_{[n]}^\eta$ (reflecting
  Section 2.3.1, where the static matrix $A_i$ serves as the inexact approximation to the unknown
  motion-coupled operator $A_{i,\Gamma}$) and writes $v_{[n]}^{\eta,\delta}$ for the noisy data
  vector $v_{[n]}^\delta$ of Section 2.2. Our formalization keeps the distinct operator and data
  symbols explicit (`AΓ` vs `A` and `v` vs `vδ`).

### 3. Initial Iterate Specialization in Termination and Convergence Wrappers (Section 2.2 & Section 4.1)

- **Source location**: Section 2.2 (Algorithm 1) and Section 4.1 (zero initialization in the
  numerical experiments).
- **Note**: The paper-level wrapper theorems
  `Papers.arxiv_2401_14202.dynamicMpiResesop_finite_termination` and
  `Papers.arxiv_2401_14202.dynamicMpiResesop_exact_convergence` specialize the initial iterate to
  $c_{(0)} = 0$ (matching the zero-initialization convention used in the paper's experiments),
  whereas `Papers.arxiv_2401_14202.dynamicMpiResesop_fejer_monotone` and the underlying
  `PaperLib.Optimization.StripeProjection.ResesopKaczmarz` theorems apply to arbitrary initial
  iterates $c_{(0)} \in \mathbb{R}_+^M$ (`posOrthant M`).

### 4. Domain Invariance in Motion Coordinate-Change Equivalences (Section 2.1.2)

- **Source location**: Section 2.1.2, Eq. (7).
- **Note**: The continuous change-of-coordinates theorems
  `Papers.arxiv_2401_14202.dynamicVoltage_motion_eq_referenceVoltage` and
  `Papers.arxiv_2401_14202.dynamicVoltage_motion_eq_staticVoltage` explicitly assume the
  domain-invariance condition `(Γinv t) '' Ω = Ω` (respectively `(Γ t) '' Ω = Ω`) so that the
  transformed spatial integral remains over the fixed field of view $\Omega$. This hypothesis is
  automatically discharged for $\Omega = \mathbb{R}^3$ (`Set.univ`) under rigid motions
  (`dynamicVoltage_rigidMotion_eq`) and for origin-centered balls under $z$-axis rotations
  (`dynamicVoltage_rotZ_ball_eq`).

## Source & Attribution

- **Title**: *Dynamic image reconstruction in MPI with RESESOP-Kaczmarz*
- **Author(s)**: Marius Nitzsche, Bernadette N Hahn
- **Copyright**: Copyright © 2024 Marius Nitzsche, Bernadette N Hahn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.14202 (`arXiv:2401.14202v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, forward-model equivalences, uncertainty estimators, positivity-constrained
  two-direction RESESOP-Kaczmarz convergence and finite-step termination theorems, and concrete
  witnesses are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`).
- Sections 3 and 4 of the preprint present numerical simulations (rotating cylinder phantoms at 7
  and 44 frames per rotation) and experimental scanner reconstructions (Bruker Biospin 3D MPI data
  of a rotating glass capillary), which are empirical evaluations rather than mathematical
  theorems; their mathematical ingredients (`1 / k` subframe subdivision, parameter scaling of
  $\zeta_i$, iteration counts, and positivity constraints) are captured in the theorems above.
- Algorithm 1 (Section 2.2) in the preprint prints $\alpha_{n,j} = \langle u_{n,j}, c_{(n)} \rangle$,
  which causes immediate stalling at the initial iterate; see `## Formalization Notes` and
  `rawAlg1_stalls_while_resesop_advances` in `Papers/arxiv_2401_14202/DynamicResesop.lean` for the
  exact analysis and repaired RESESOP formulation.

## Module Map

### Paper Modules (`Papers/arxiv_2401_14202/`)

- [`Papers/arxiv_2401_14202.lean`](Papers/arxiv_2401_14202/): root export module importing all
  three paper components.
- [`Papers/arxiv_2401_14202/ContinuousModel.lean`](Papers/arxiv_2401_14202/ContinuousModel.lean):
  continuous stationary MPI convolution kernel $S(x, t)$ and voltage equation (Eq. (1)),
  time-dependent concentration model (Eq. (3)), piecewise-constant temporal partition
  $I = \bigsqcup I_i$ and step coupling $\gamma$ (Eq. (5)), motion model $c(x, t) = c_0(\Gamma_t(x))$
  with change-of-coordinates equivalence, and 3D unit-box, rigid-motion, and $z$-axis rotation
  witnesses.
- [`Papers/arxiv_2401_14202/DiscreteModel.lean`](Papers/arxiv_2401_14202/DiscreteModel.lean):
  quadrature-discretized stationary linear system $A c = v$ (Eq. (2)), instantaneous discretized
  equation (Eq. (4)), piecewise-static subproblem systems $A_i c_{\tau_i} = v_i$ (Eq. (6)),
  $1 / k$ subframe index bijections, motion-coupled forward operators
  $A_{i, \Gamma} = A_i M_{\Gamma, i}$ (Eq. (7)), operator-norm model-inexactness bound
  $\|A_i - A_{i,\Gamma}\| \le \|A_i\| \|I - M_{\Gamma, i}\|$, and a two-voxel cyclic-swap witness.
- [`Papers/arxiv_2401_14202/DynamicResesop.lean`](Papers/arxiv_2401_14202/DynamicResesop.lean):
  data-driven total inexactness estimators $\zeta_i$ (full-frame data difference $\|v_0 - v_i\|$,
  piecewise cubic Hermite interpolation across comparable subframe fragments, and
  regularized-Kaczmarz MSE), two-search-direction sets $J_n = \{n_-, n\}$, positivity projection
  onto $\mathbb{R}_+^M$, stripe containment, two-stage Pythagorean Fejér monotonicity, finite-step
  termination ($\tau = 1.001$), exact-data residual convergence, a jointly inhabited two-frame MPI
  witness, and the Algorithm 1 stripe-center counterexample.

### Supporting Optimization Modules (`PaperLib/Optimization/StripeProjection/`)

- `PaperLib.Optimization.StripeProjection.Basic`: real Hilbert-space affine hyperplanes,
  closed stripes, finite stripe intersections, closed-form metric projections, Pythagorean
  descent, `1`-Lipschitz nonexpansiveness, and nonnegative-orthant projection on
  `EuclideanSpace ℝ (Fin M)`.
- `PaperLib.Optimization.StripeProjection.ResesopKaczmarz`: general Hilbert-space
  RESESOP-Kaczmarz algorithm for inexact multi-subproblem linear inverse problems with optional
  closed convex constraint set `K`, universal stripe containment, two-stage Fejér monotonicity,
  quantitative finite-step termination, and exact-data $\ell^2$ residual convergence.
- `PaperLib.Optimization.StripeProjection.Witnesses`: concrete finite-dimensional benchmark and
  hypothesis-sharpness witnesses for $1 < \tau$ and $\|c^*\| \le \rho$.
