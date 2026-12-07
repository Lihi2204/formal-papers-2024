# Wavespeed Selection and Interstitial Gap Formation in an Acid-Mediated Cancer Invasion Model

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
the analytical models, traveling-wave ordinary differential equation analysis, wavespeed selection
mechanisms, and large-death-rate matched asymptotic expansion from `arXiv:2411.12232v2`.

## Formalization Notes

The notes below record two statement discrepancies identified in the compiled LaTeX source
(`article.tex`, `arXiv:2411.12232v2`) of Yuhui Chen and Michael C.
Dallaston, *Wavespeed selection and interstitial gap formation in an acid-mediated cancer invasion
model*, together with compiling Lean 4 counterexamples and amended formulations.

### 1. Eigenvector for $\lambda_1 = \gamma / c$ at the Invaded Equilibrium $(1, 0, 0)$

* **Source location**: `article.tex`, line 222,
  `\eqref{eqs:eigsAtNegativeInfinity}`.
* **Stated formula**: For the traveling-wave ODE system
  $$U' = W, \qquad V' = \frac{\gamma}{c} U V, \qquad W' = \frac{1}{1 - V}\left(\frac{\gamma}{c} U V W - c W - U(1 - U - V)\right),$$
  the linearization at the invaded equilibrium $(U, V, W) = (1, 0, 0)$ has Jacobian matrix
  $$J(1, 0, 0) = \begin{bmatrix} 0 & 0 & 1 \\ 0 & \gamma / c & 0 \\ 1 & 1 & -c \end{bmatrix}$$
  with eigenvalues $\lambda_1 = \gamma / c$ and $\lambda_{2,3} = (-c \pm \sqrt{c^2 + 4})/2$. The
  preprint states the corresponding eigenvectors as
  $$\bm{E}_1 = \begin{bmatrix} 0 \\ 1 \\ 0 \end{bmatrix}, \qquad \bm{E}_{2,3} = \begin{bmatrix} 1 \\ 0 \\ \lambda_{2,3} \end{bmatrix}.$$
* **Note**: Because the third component of the vector field contains $-U(1 - U - V)$, the
  $(3, 2)$ entry of $J(1, 0, 0)$ is $\partial F_3 / \partial V\,(1, 0, 0) = +1 \neq 0$ (whereas in
  the Colson system without $-U V$ crowding inhibition, that entry vanishes). Consequently,
  $$J(1, 0, 0)\begin{bmatrix} 0 \\ 1 \\ 0 \end{bmatrix} = \begin{bmatrix} 0 \\ \gamma / c \\ 1 \end{bmatrix},$$
  whose third coordinate is $1 \neq 0$, so $[0, 1, 0]^T$ is not an eigenvector of $J(1, 0, 0)$ for
  any $\gamma, c \in \mathbb{R}$.
* **Formalized counterexample and repair** (`Papers/arxiv_2411_12232/PhaseSpace.lean`):
  * Counterexamples: `paperInvadedVec1_not_eigenvector` (for all $\gamma, c \in \mathbb{R}$),
    `not_eigenvector_fderiv_invasionODEField_paperInvadedVec1` (directly on the Fréchet derivative
    of `invasionODEField`), and `paperInvadedVec1_counterexample_unit` (explicit witness at
    $(\gamma, c) = (1, 1)$).
  * Repair: `invadedJacobian_mulVec_eigvec1Scaled` establishes that
    $$\widetilde{\bm{E}}_1 = \begin{bmatrix} 1 \\ (\gamma / c)^2 + \gamma - 1 \\ \gamma / c \end{bmatrix}$$
    is an exact $\lambda_1$-eigenvector for every $c \neq 0$, normalizing to `invadedEigvec1`
    with unit $V$-component whenever $\lambda_1 \neq \lambda_2$ (`invadedJacobian_mulVec_eigvec1`).
    At the resonance $\lambda_1 = \lambda_2$ (where $(\gamma / c)^2 + \gamma - 1 = 0$), the
    geometric $\lambda_1$-eigenspace is 1-dimensional spanned by $[1, 0, \lambda_2]^T$ with a
    rank-2 generalized eigenvector $[0, \sqrt{c^2 + 4}, 1]^T$
    (`invadedJacobian_resonance_eigenspace`), while the 2-dimensional unstable subspace and smooth
    local unstable manifold persist for all $\gamma > 0$ and $c > 0$
    (`finrank_unstableSubspace_invadedEquilibrium`, `exists_invaded_localUnstableManifold`).

### 2. Sign of the Fast-Mode Eigenvector Perturbation in the Inner Boundary Condition

* **Source location**: `article.tex`, lines 416–425,
  `\eqref{eq:innerProblemIC}`.
* **Stated formula**: For the rescaled inner system
  $$\frac{\mathrm{d}\hat{U}}{\mathrm{d}z} = \hat{W}, \qquad \frac{\mathrm{d}V}{\mathrm{d}z} = \frac{1}{2}\hat{U} V, \qquad \frac{\mathrm{d}\hat{W}}{\mathrm{d}z} = \frac{1}{1 - V}\left(\frac{1}{2}\hat{U} V \hat{W} - 2\hat{W} - \hat{U}(1 - V)\right)$$
  with $0 < V_\infty < 1$ and fast negative eigenvalue
  $$\Lambda = -\frac{1}{1 - V_\infty}\left(1 + \sqrt{1 - (1 - V_\infty)^2}\right) < -1,$$
  the preprint writes the boundary condition along the fast-decay eigenvector as
  $$\begin{bmatrix} \hat{U} \\ V \\ \hat{W} \end{bmatrix} \sim \begin{bmatrix} 0 \\ V_\infty \\ 0 \end{bmatrix} + \begin{bmatrix} \Lambda \\ V_\infty / 2 \\ \Lambda^2 \end{bmatrix} \mathrm{e}^{\Lambda z}, \qquad z \to \infty,$$
  and subsequently states (lines 437–443) that backward integration as $z \to -\infty$ yields
  $\hat{U} \sim -A_I (z - z_I) \mathrm{e}^{-(z - z_I)}$ with $A_I > 0$ (and physically
  $\hat{U} > 0$ and $0 < V < V_\infty$).
* **Note**: Because $\Lambda < -1 < 0$ and $V_\infty / 2 > 0$, adding
  $+\,[\Lambda, V_\infty / 2, \Lambda^2]^T \mathrm{e}^{\Lambda z}$ forces $\hat{U}(z) < 0$,
  $V(z) > V_\infty$, and $\hat{W}(z) > 0$ for all sufficiently large $z$. Integrating backward in
  $z$ preserves $u(t) := -\hat{U}(z_1 - t) > 0$, $v(t) := V(z_1 - t) > V_\infty$, and
  $w(t) - u(t) > 0$, yielding exponential growth $u(t) \ge u(0)\mathrm{e}^t$ and doubly
  exponential growth $v(t) \ge v(0)\exp\bigl(\frac{u(0)}{2}(\mathrm{e}^t - 1)\bigr)$. Hence $v(t)$
  reaches the singular barrier $V = 1$ in finite backward $z$, so no global solution on
  $\mathbb{R}$ with $V < 1$ exists with the $+1$ sign.
* **Formalized counterexample and repair**
  (`Papers/arxiv_2411_12232/InnerProblem.lean`, `InnerBranch.lean`, `InnerAsymptotics.lean`):
  * Counterexamples: `eventually_neg_U_and_gt_V_of_positive_sign_branch` and
    `not_exists_global_innerSolution_positive_sign_branch` prove that for every $V_\infty \in (0, 1)$,
    no global solution of `innerODEField` with $V(z) < 1$ on $\mathbb{R}$ can satisfy the
    $+1$-signed asymptotic condition as $z \to +\infty$.
  * Repair: Subtracting the fast eigenvector (corresponding to negative amplitude $r_3 < 0$,
    normalized by spatial translation to $r_3 = -1$),
    $$\begin{bmatrix} \hat{U} \\ V \\ \hat{W} \end{bmatrix} \sim \begin{bmatrix} 0 \\ V_\infty \\ 0 \end{bmatrix} - \begin{bmatrix} \Lambda \\ V_\infty / 2 \\ \Lambda^2 \end{bmatrix} \mathrm{e}^{\Lambda z}, \qquad z \to \infty,$$
    produces a unique global solution on $\mathbb{R}$ (`exists_global_innerFastBranch`,
    `innerFastSolutionU`, `innerFastSolutionV`, `innerFastSolutionW`) satisfying $\hat{U}(z) > 0$,
    $0 < V(z) < V_\infty < 1$, and $\hat{W}(z) < 0$ for all $z \in \mathbb{R}$, with backward
    asymptotic behavior $\hat{U}(z) = -A_I(V_\infty)(z - z_I)\mathrm{e}^{-(z - z_I)} + o(\mathrm{e}^{-z})$
    as $z \to -\infty$ and strictly positive prefactor $A_I(V_\infty) > 0$ (`innerPrefactorAI_pos`).

## Source & Attribution

- **Title**: *Wavespeed selection and interstitial gap formation in an acid-mediated cancer invasion model*
- **Author(s)**: Yuhui Chen, Michael C. Dallaston
- **Copyright**: Copyright © 2025 Yuhui Chen, Michael C. Dallaston (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.12232 (`arXiv:2411.12232v2`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Chen and Dallaston study a two-component reaction--diffusion model of acid-mediated cancer invasion
in which an invading tumour cell population $u(x, t)$ degrades a stationary resident healthy-cell
population $v(x, t)$ at nondimensional rate $\gamma > 0$, while $v$ inhibits both the nonlinear
diffusive flux $(1 - v)\partial_x u$ and the carrying capacity $u(1 - u - v)$:

$$\frac{\partial u}{\partial t} = \frac{\partial}{\partial x}\left[(1 - v)\frac{\partial u}{\partial x}\right] + u(1 - u - v), \qquad \frac{\partial v}{\partial t} = -\gamma u v.$$

Using the traveling-wave coordinate $z = x - ct$, the PDE system reduces to a three-dimensional
autonomous ODE system connecting the invaded equilibrium $(1, 0, 0)$ at $z \to -\infty$ to a
resident equilibrium $(0, V_\infty, 0)$ at $z \to +\infty$. In the large-death-rate limit
$\gamma \to \infty$, matched asymptotic analysis across an outer critical Fisher--KPP region
($c = 2$), a subcritical intermediate spiral region ($c = 2 - \delta$, $0 < \delta \ll 1$), and a
rescaled inner region ($U = \gamma^{-1}\hat{U}$, $W = \gamma^{-1}\hat{W}$) yields the two-term
logarithmic wavespeed expansion

$$\delta \sim \pi^2 \left[\log\left(\frac{A_0}{A_I}\gamma\right)\right]^{-2} \sim \frac{\pi^2}{[\log\gamma]^2} + \frac{2\pi^2\log(A_I / A_0)}{[\log\gamma]^3}$$

and the logarithmic interstitial gap width $z_I - z_0 \sim \delta^{-1/2}\pi \sim \log\gamma$.

## Module Structure

| Module | Paper Section | Formalized Content |
|:--- |:--- |:--- |
| [`Papers/arxiv_2411_12232.lean`](Papers/arxiv_2411_12232/) | All | Top-level module re-exporting all nine components. |
| [`Model.lean`](Papers/arxiv_2411_12232/Model.lean) | §§1–3 | Fisher--KPP, Brunet--Derrida cut-off, Gatenby--Gawlinski, Gallay--Mascia, Colson, and acid-invasion PDEs; exact resident-cell integration; Bramson front asymptotics; 3D traveling-wave ODE `invasionODEField` and exact PDE equivalence; equilibria classification and heteroclinic wave properties. |
| [`PhaseSpace.lean`](Papers/arxiv_2411_12232/PhaseSpace.lean) | §3 | Fréchet derivatives, characteristic polynomials, eigenvectors, resonance Jordan block, exponential dichotomy, and smooth 2D local unstable manifold at `(1, 0, 0)`; linearization and eigenstructure at `(0, V_∞, 0)`. |
| [`WaveSpeedSelection.lean`](Papers/arxiv_2411_12232/WaveSpeedSelection.lean) | §§3, 5 | Exponential-decay wavespeed formula `c = (1 - V_∞)(a + 1 / a)`, supercritical decay threshold, critical threshold `V_c = 1 - c / 2`, spiral sign-change obstruction (`V_∞ < V_c`), near-`V`-axis two-mode sign/decay trichotomy (`V_∞ = V_s`), and degenerate-diffusion (`V_∞ = 1`) algebraic tail. |
| [`OuterIntermediate.lean`](Papers/arxiv_2411_12232/OuterIntermediate.lean) | §4.1 | Outer critical (`c = 2`) Fisher--KPP front, uniqueness up to translation, repeated-eigenvalue far-field tail `U₀(z) = A₀ (z - z₀) e^{-(z - z₀)} + o(e^{-z})` with `0 < A₀ < e`, and prefactor limit `ℓ(z) → log A₀`. |
| [`IntermediateRegion.lean`](Papers/arxiv_2411_12232/IntermediateRegion.lean) | §§4.1, 4.3 | Subcritical (`c = 2 - δ`) intermediate ODE general solution, exact IVP vs leading-order sinusoidal profile `U_M`, outer-matching limits, least positive zero at `z₀ + π δ^{-1/2}`, and inner-matching limit `-A₀ ξ e^{-ξ}`. |
| [`InnerProblem.lean`](Papers/arxiv_2411_12232/InnerProblem.lean) | §4.2 | Rescaled inner ODE `innerODEField`, rescaling limit `γ → ∞`, fast eigenvalue `Λ(V_∞) < -1` and eigenbasis, finite-`z` barrier counterexample for the `+1`-signed inner boundary condition, and contraction-mapping bounds. |
| [`InnerBranch.lean`](Papers/arxiv_2411_12232/InnerBranch.lean) | §4.2 | Local existence via Banach contraction at `+∞` and global backward continuation on `ℝ` for the repaired `-1`-signed fast-mode stable branch. |
| [`InnerAsymptotics.lean`](Papers/arxiv_2411_12232/InnerAsymptotics.lean) | §4.2 | `z → -∞` asymptotics of the global inner branch, super-exponential decay of `V`, existence and uniqueness of `(A_I(V_∞), z_I)` with `A_I(V_∞) > 0`, translation invariance across `r₃ < 0`, and prefactor limit `ℓ_I(z) → log A_I(V_∞)`. |
| [`AsymptoticMatching.lean`](Papers/arxiv_2411_12232/AsymptoticMatching.lean) | §§4.3, 5 | Intermediate-to-inner prefactor matching, two-term logarithmic wavespeed expansion with `O((log γ)⁻⁴)` remainder, first-order residual `δ₁`, branch ordering in `A_I`, logarithmic interstitial gap width `z_I - z₀ ~ log γ`, slow-wave Gatenby--Gawlinski comparison, and end-to-end matching theorem. |

## Scope

* All definitions, constructions, and theorems are formalized in Lean 4 under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.
* Numerical PDE simulations (`fig1PDESolutions`, `fig2WaveSpeedComparison`, `fig3WaveSpeedvsIC`)
  and `AUTO-07p` numerical continuation computations (`fig4PhasePlanes`, `fig6BigGammaProfiles`,
  `Fig8U0Asymptotics`, `fig9VinfAI`, `fig10AsymptoticWaveSpeed`) are analytical/numerical
  illustrations in the preprint; the underlying analytical definitions, ODE boundary-value
  structures, asymptotic prefactors (`outerPrefactorA0`, `innerPrefactorAI`), and limit formulas
  (`tendsto_outerEll_outerU0`, `tendsto_innerEll_innerFastSolution_atBot`,
  `canonical_asymptotic_wavespeed_and_gap`) are formalized unconditionally.
* Two statement discrepancies in `arXiv:2411.12232v2` are documented with compiling counterexamples
  and amended theorems in `## Formalization Notes`.
