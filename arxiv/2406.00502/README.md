# Non-Geodesically-Convex Optimization in the Wasserstein Space (`arXiv:2406.00502v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hoang Phuc Hau Luu, Hanlin Yu, Bernardo Williams, Petrus Mikkola,
Marcelo Hartmann, Kai Puolamäki, and Arto Klami, *Non-geodesically-convex optimization in the
Wasserstein space* (`arXiv:2406.00502v3`), proved **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero custom axioms.

---

## Formalization Notes

This document records the statement discrepancies identified in the compiled LaTeX source
(`plain.tex`, `arXiv:2406.00502v3`) of Hoang Phuc Hau Luu,
Hanlin Yu, Bernardo Williams, Petrus Mikkola, Marcelo Hartmann, Kai Puolamäki, and Arto Klami,
*Non-geodesically-convex optimization in the Wasserstein space*, together with formal
counterexamples (all proved under standard Lean axioms) and the sharp amended statements
formalized in `Papers/arxiv-2406.00502/`.

---

### 1. Sub-Optimality Gap Threshold in the Wasserstein Łojasiewicz Inequality (Assumption 5 / `assump:lojaciewicz`, Theorem 4 / `thm:objKL`, Theorem 5 / `thm:wassKL`)

- **Source location**: `plain.tex:414` (Assumption 5, `\label{assump:lojaciewicz}`), `plain.tex:430` (Theorem 4, `\label{thm:objKL}`), and `plain.tex:446` (Theorem 5, `\label{thm:wassKL}`) in `arXiv:2406.00502v3`.
- **Printed statement**: Assumption 5 (`assump:lojaciewicz`) takes $r_0 \in (\mathcal{F}^*, +\infty]$ and requires the Wasserstein Łojasiewicz inequality
  $$c(\mathcal{F}(\mu) - \mathcal{F}^*)^\theta \le \inf\{\|\xi\|_{L^2(\mu)} : \xi \in \partial_F^- \mathcal{F}(\mu)\}$$
  for all $\mu \in \mathcal{P}_2(\mathbb{R}^d)$ with $\mathcal{F}(\mu) - \mathcal{F}^* < r_0$, while Theorem 4 (`thm:objKL`) (and Theorem 5 (`thm:wassKL`), which invokes the same hypotheses) assumes a warm-started initialization $\mu_0 \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$ satisfying $\mathcal{F}(\mu_0) < r_0$.
- **Note**: When the global minimum $\mathcal{F}^*$ is negative, choosing $r_0 \in (\mathcal{F}^*, 0]$ renders the Łojasiewicz region $\{\mu : \mathcal{F}(\mu) - \mathcal{F}^* < r_0\}$ empty, and even when $r_0 > 0$, the unshifted condition $\mathcal{F}(\mu_0) < r_0$ does not imply the sub-optimality bound $\mathcal{F}(\mu_0) - \mathcal{F}^* < r_0$. In Appendix B.5 (`plain.tex:1402`), the authors' own proof invokes the Łojasiewicz inequality at $\mu_0$ via $\mathcal{F}(\mu_0) - \mathcal{F}^* < r_0$.
- **Formal counterexample**: `Papers.arxiv_2406_00502.exists_counterexample_objKL_sublevel_threshold` in `Papers/arxiv-2406.00502/SublevelCounterexample.lean` constructs explicit smooth DC potentials $G, H : \mathbb{R} \to \mathbb{R}$ (with $1$-Lipschitz $\nabla H$) and a proper convex indicator $\mathscr{H}$ on $\mathcal{P}_2(\mathbb{R})$ satisfying `MainProblemAssumptions`, global infimum $\varphi^* = -7 - V_0/2 = -43/6 < 0$ (where $V_0 = \int_{\mathbb{R}} \|x\|^2\,d\mu_0(x) = 1/3$), and the Wasserstein Łojasiewicz inequality with $r_0 = 1$, $c = \sqrt{2}$, and $\theta = 0$ on $\{\mu : \mathcal{F}(\mu) - \varphi^* < 1\}$, together with an absolutely continuous stationary initialization $\mu_0$ satisfying $\varphi^* < 1$ and $\mathcal{F}(\mu_0) = -5 - V_0/2 = -31/6 < 1$ for which the semi Forward-Backward Euler iterates remain constant ($\mu_n = \mu_0$) with $\mathcal{F}(\mu_n) - \varphi^* = 2$ for all $n \in \mathbb{N}$.
- **Formalization**: Require $r_0 \in (0, +\infty]$ in `SatisfiesWassersteinLojasiewicz` (`Papers/arxiv-2406.00502/Defs.lean`) and replace $\mathcal{F}(\mu_0) < r_0$ by $\mathcal{F}(\mu_0) - \varphi^* < r_0$. Under this shifted sub-optimality threshold, `Papers.arxiv_2406_00502.objective_lojasiewicz_convergence` and `Papers.arxiv_2406_00502.wasserstein_lojasiewicz_convergence` (`Papers/arxiv-2406.00502/LojasiewiczRates.lean`) establish all finite-step, linear, and sublinear convergence rates.

---

### 2. Effective-Domain Hypothesis for Local Minimizers (Lemma 5 / `lem:Frechetlocal`)

- **Source location**: `plain.tex:676–678` (Lemma 5, `\label{lem:Frechetlocal}`) in `arXiv:2406.00502v3`.
- **Printed statement**: Let $\phi : \mathcal{P}_2(X) \to \mathbb{R} \cup \{+\infty\}$ be a proper function, and let $\mu^*$ be a local minimizer of $\phi$; then $\mu^*$ is a Fréchet stationary point of $\phi$ ($0 \in \partial_F^- \phi(\mu^*)$).
- **Note**: Following Ambrosio, Gigli, and Savaré (*Gradient Flows in Metric Spaces and in the Space of Probability Measures*, Definition 10.1.1; `plain.tex:223`), the Fréchet subdifferential $\partial_F^- \phi(\mu^*)$ is defined only at points $\mu^* \in \mathrm{dom}(\phi)$ where $\phi(\mu^*) < +\infty$. If $\mu^* \notin \mathrm{dom}(\phi)$ is an isolated point of the effective domain (so $\phi(\mu^*) = +\infty$ while $\phi(\mu) = +\infty$ on a neighborhood of $\mu^*$), then $\mu^*$ is a local minimizer of $\phi$ with $\partial_F^- \phi(\mu^*) = \emptyset$.
- **Formal counterexample**: `Papers.arxiv_2406_00502.exists_isLocalMinimizer_not_isFrechetStationaryPoint` in `Papers/arxiv-2406.00502/SubdiffCalculus.lean` exhibits the proper indicator functional $\varphi(\nu) = 0$ if $\nu = \delta_1$ and $+\infty$ otherwise on $\mathcal{P}_2(\mathbb{R})$, for which $\mu^* = \delta_0 \notin \mathrm{dom}(\varphi)$ is a local minimizer that is not a Fréchet stationary point.
- **Formalization**: Adding the hypothesis $\mu^* \in \mathrm{dom}(\varphi)$ yields `Papers.arxiv_2406_00502.isFrechetStationaryPoint_of_isLocalMinimizer` (`Papers/arxiv-2406.00502/SubdiffCalculus.lean`). In `Papers.arxiv_2406_00502.isCriticalPoint_of_isLocalMinimizer` (Lemma 7, `lem:critlocal`), the corresponding hypothesis $\mu^* \in \mathrm{dom}(\mathcal{F})$ holds automatically whenever $\mathcal{F}(\mu^*) < +\infty$.

---

### 3. Strong vs. Weak Fréchet Subdifferential in the Generalized Geodesic Inequality (Lemma 10 / `lem:generalgeoineq`)

- **Source location**: `plain.tex:782–788` (Lemma 10, `\label{lem:generalgeoineq}`) in `arXiv:2406.00502v3`.
- **Printed statement**: Let $\mathcal{G} : \mathcal{P}_2(X) \to \mathbb{R} \cup \{+\infty\}$ be proper, lower semicontinuous, and convex along generalized geodesics, and let $\nu \in \mathcal{P}_{2,\mathrm{abs}}(X)$ and $\mu, \pi \in \mathcal{P}_2(X)$. If $\xi \in \partial \mathcal{G}(\mu)$, then
  $$\int_X \langle \xi \circ T_\nu^\mu(x), T_\nu^\pi(x) - T_\nu^\mu(x) \rangle\,d\nu(x) \le \mathcal{G}(\pi) - \mathcal{G}(\mu),$$
  where the paper defines $\partial \mathcal{G}$ as the regular/weak Fréchet subdifferential $\partial_F^- \mathcal{G}$ (`plain.tex:228`).
- **Note**: In dimension $d \ge 2$, the weak Fréchet subdifferential $\partial_F^- \mathcal{G}(\mu)$ contains the entire orthogonal complement $(\mathrm{Tan}_\mu \mathcal{P}_2(\mathbb{R}^d))^\perp$ (Theorem 6, `thm:characFrechet`), including divergence-free vector fields that vanish against optimal displacements $T_\mu^\pi - \mathrm{id}$ from $\mu$ yet fail to be orthogonal to non-optimal generalized-geodesic variations $T_\nu^\pi \circ (T_\nu^\mu)^{-1} - \mathrm{id}$ anchored at a third measure $\nu$. In Ambrosio, Gigli, and Savaré (*Gradient Flows*, Definition 10.1.1 and Lemma 10.3.8) and Salim et al. (2020, Lemma 2), the generalized geodesic subgradient inequality holds for the *strong* Fréchet subdifferential $\partial_S \mathcal{G}(\mu)$ (which requires the subgradient inequality to hold along arbitrary couplings in $\Gamma(\mu, \pi)$, not only optimal couplings).
- **Formal counterexample**: `Papers.arxiv_2406_00502.exists_counterexample_weak_generalizedGeodesic_subgradient_ineq` in `Papers/arxiv-2406.00502/GeneralizedGeodesicCounterexample.lean` constructs for $\mathcal{G} \equiv 0$ on $\mathcal{P}_2(\mathbb{R}^2)$ three smooth compactly supported absolutely continuous laws $\nu, \mu, \pi \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^2)$ and a smooth divergence-free vector field $\xi \in \partial_F^- \mathcal{G}(\mu) \cap (\mathrm{Tan}_\mu \mathcal{P}_2(\mathbb{R}^2))^\perp$ such that
  $$\int_{\mathbb{R}^2} \langle \xi \circ T_\nu^\mu(x), T_\nu^\pi(x) - T_\nu^\mu(x) \rangle\,d\nu(x) > 0 = \mathcal{G}(\pi) - \mathcal{G}(\mu).$$
- **Formalization**: Stating the inequality for $\xi \in \partial_S \mathcal{G}(\mu)$ yields `Papers.arxiv_2406_00502.generalizedGeodesic_subgradient_ineq` (`Papers/arxiv-2406.00502/SemiFBEuler.lean`). Because the JKO subgradient $(\mathrm{id} - T_{\mu_{n+1}}^{\nu_{n+1}})/\eta$ belongs to the strong Fréchet subdifferential (`Papers.arxiv_2406_00502.jko_optimalTransportMap_mem_strongFrechetSubdiff`), `descent_lemma` and all downstream convergence theorems hold without modification.

---

### 4. Lower Semicontinuity and Limit Absolute Continuity in Closedness of the Fréchet Subdifferential Graph (Theorem 8 / `thm:closesubdiff`)

- **Source location**: `plain.tex:1137–1150` (Theorem 8, `\label{thm:closesubdiff}`) in `arXiv:2406.00502v3`.
- **Printed statement**: Let $\phi$ be a geodesically convex functional satisfying $\mathrm{dom}(\partial \phi) \subset \mathcal{P}_{2,\mathrm{abs}}(X)$. Let $\{\mu_n\}_{n \in \mathbb{N}}$ converge in $W_2$ to $\mu \in \mathrm{dom}(\phi)$, and let $\xi_n \in \partial \phi(\mu_n)$ satisfy $\sup_{n \in \mathbb{N}} \int_X \|\xi_n(x)\|^2\,d\mu_n(x) < +\infty$ and converge weakly to $\xi \in L^2(X, X, \mu)$ against $C_c^\infty(X)$ test functions. Then $\xi \in \partial \phi(\mu)$.
- **Note**: In Ambrosio, Gigli, and Savaré (*Gradient Flows*, Lemma 10.1.3 and Proposition 10.3.18), graph closedness requires $\phi$ to be proper and lower semicontinuous and requires the limit measure $\mu$ itself to belong to $\mathcal{P}_{2,\mathrm{abs}}(X)$ (the inclusion $\mathrm{dom}(\partial \phi) \subset \mathcal{P}_{2,\mathrm{abs}}(X)$ does not prevent $\mu \in \mathrm{dom}(\phi) \setminus \mathrm{dom}(\partial \phi)$ from being singular). Both hypotheses are essential:
  1. Without lower semicontinuity, a proper geodesically convex functional whose effective domain (hence subdifferential domain) is contained in $\mathcal{P}_{2,\mathrm{abs}}(\mathbb{R})$ can jump upward at $\mu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R})$ so that $\xi_n = 0 \in \partial_F^- \phi(\mu_n)$ converges weakly to $\xi = 0 \notin \partial_F^- \phi(\mu)$.
  2. Without $\mu \in \mathcal{P}_{2,\mathrm{abs}}(X)$, a proper lower semicontinuous geodesically convex functional with $\mathrm{dom}(\partial_F^- \phi) \subset \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R})$ can have $\mu_n \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R})$ converging in $W_2$ to $\mu = \delta_0 \in \mathrm{dom}(\phi) \setminus \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R})$ with bounded subgradients $\xi_n \in \partial_F^- \phi(\mu_n)$ converging weakly to $\xi = 0 \notin \partial_F^- \phi(\mu)$.
- **Formal counterexamples**:
  - `Papers.arxiv_2406_00502.exists_counterexample_closesubdiff_without_lsc` (`Papers/arxiv-2406.00502/SubdiffGraph.lean`) constructs a proper, geodesically convex (non-lower-semicontinuous) functional $\varphi$ on $\mathcal{P}_2(\mathbb{R})$ supported on the centered-uniform geodesic segment $\{U([-a/2, a/2]) : a \in (0, 1]\} \subseteq \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R})$ (so $\mathrm{dom}(\partial_F^- \varphi) \subseteq \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R})$), with $\mu_n = U([-a_n/2, a_n/2]) \to \mu = U([-1/2, 1/2])$ in $W_2$ and $\xi_n = 0 \in \partial_F^- \varphi(\mu_n)$ converging weakly to $0 \notin \partial_F^- \varphi(\mu)$.
  - `Papers.arxiv_2406_00502.exists_counterexample_closesubdiff_without_isAbsCont` (`Papers/arxiv-2406.00502/SubdiffGraph.lean`) restricts the affine quantile functional $\nu \mapsto -\langle F_\nu^{-1}, u_0\rangle_{L^2(0,1)}$ to the compact (hence closed) geodesic segment $K = \{U([-a/2, a/2]) : a \in [0, 1]\}$ (setting $\varphi = +\infty$ off $K$), yielding a proper, lower semicontinuous, geodesically convex functional with $\partial_F^- \varphi(\delta_0) = \emptyset$ and hence $\mathrm{dom}(\partial_F^- \varphi) \subseteq \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R})$, together with $\mu_n \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R})$ converging in $W_2$ to $\mu = \delta_0 \in \mathrm{dom}(\varphi) \setminus \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R})$ and $\xi_n \in \partial_F^- \varphi(\mu_n)$ with constant $L^2(\mu_n)$ norm converging weakly to $0 \notin \partial_F^- \varphi(\mu)$.
- **Formalization**: Assuming $\varphi$ is proper and lower semicontinuous and $\mu_n, \mu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$, `Papers.arxiv_2406_00502.mem_frechetSubdiff_of_tendsto_weak` (`Papers/arxiv-2406.00502/SubdiffGraph.lean`) and its $C_c^\infty(\mathbb{R}^d)$ test-function form `Papers.arxiv_2406_00502.mem_frechetSubdiff_of_tendsto_weak_smoothCompact` (`Papers/arxiv-2406.00502/SubdiffGraphSmooth.lean`) prove $\xi \in \partial_F^- \varphi(\mu)$. In `Papers.arxiv_2406_00502.asymptotic_convergence` (Theorem 1, `thm:asymptoticconvergence`), $\mathscr{H}$ is proper and lower semicontinuous and the JKO subgradients are evaluated along $\nu_{n+1} \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$ converging to $\nu^* = (I + \eta S)_{\#}\mu^* \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$, so all hypotheses hold.

## Source & Attribution

- **Title**: *Non-geodesically-convex optimization in the Wasserstein space*
- **Author(s)**: Hoang Phuc Hau Luu, Hanlin Yu, Bernardo Williams, Petrus Mikkola, Marcelo Hartmann, Kai Puolamäki, Arto Klami
- **Copyright**: Copyright © 2024 Hoang Phuc Hau Luu, Hanlin Yu, Bernardo Williams, Petrus Mikkola, Marcelo Hartmann, Kai Puolamäki, Arto Klami (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.00502 (`arXiv:2406.00502v3`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Formalization Overview

This formalization covers the mathematical definitions, assumptions, lemmas, propositions,
theorems, remarks, and appendix derivations in `plain.tex`
(`arXiv:2406.00502v3`), built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))`, `TauCeti.optimalTransportMap`,
`TauCeti.frechetSubdiff`, `TauCeti.strongFrechetSubdiff`, `TauCeti.wassersteinTangentSpace`,
`TauCeti.ConvexAlongGeneralizedGeodesics`, `TauCeti.interactionEnergy`,
`TauCeti.boltzmannEntropy`, and `Matrix.PosSemidef.kernelMeanEmbedding`):

1. **Wasserstein Subdifferential Calculus & Optimality Conditions (Section 2, Section 3.2, Appendix A.1)**:
   - Change-of-variables transfer lemmas (`lem:transfer`), Brenier optimal transport map
     composition identity (`lem:optindentity`), and optimal-transport characterization of the
     Fréchet subdifferential (`thm:characFrechet`).
   - Quadratic growth and $L^2(\mu)$ integrability of Euclidean convex subgradient selectors
     (`gradquadraticgr`, `eq:Squadratic`), measurable Borel subgradient selector existence on
     $\mathbb{R}^d$ (`app:existenceborel`, backed by the general Federer–Morse Borel section
     theorem in `PaperLib.MeasureTheory.Constructions.FedererMorse`), and Lebesgue absolute
     continuity along forward steps $(I + \eta S)_{\#}\mu$ (`lem:abscont`, `eq:Tmunnu`).
   - Tangent-projection invariance of $\partial_F^- \varphi(\mu)$ on $\mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$,
     local-to-Fréchet optimality (`lem:Frechetlocal`), global optimality of Fréchet stationary
     points under geodesic convexity (`lem:suffiglobal`), Fréchet subdifferential sum rule
     (`lem:sumrule`, `eq:sumrule`), and local-to-critical-point necessity (`lem:critlocal`).
2. **Semi Forward-Backward Euler Scheme & Convergence Analysis (Sections 3–4, Appendix B)**:
   - Uniqueness and strong Fréchet optimality of JKO proximal updates (`eq:Tmun1nu`),
     generalized geodesic subgradient inequality (`lem:generalgeoineq`), existence and
     Lebesgue absolute continuity of semi Forward-Backward Euler sequences (`eq:semiFBEuler`),
     the descent inequality (`lem:descent`, `eq:secondinequality`), and summability of squared
     iterate distances (`eq:finitesum`).
   - Subsequential Wasserstein convergence of semi Forward-Backward Euler iterates to critical
     points (`thm:asymptoticconvergence`), including the closedness of the Fréchet
     subdifferential graph under Wasserstein and weak $L^2$ convergence (`thm:closesubdiff`,
     `eq:weakconvergence`).
   - Non-asymptotic $O(1/\sqrt{N})$ convergence rates in squared Wasserstein gradient mapping norm
     (`thm:gradientmapping`) and in Fréchet subdifferential distance to zero (`thm:frechetnonasymp`).
   - Nonincreasing sequence rate lemma (`lem:skp1`, `eq:descentsk`) and finite-step, linear, and
     sublinear convergence rates in objective value (`thm:objKL`) and Wasserstein distance
     (`thm:wassKL`) under the Wasserstein Łojasiewicz inequality (`assump:lojaciewicz`), together
     with the Gibbs KL divergence and logarithmic Sobolev inequality specialization
     (`rmk:connectionLojaLSI`).
3. **Variational JKO Reformulation & Machine-Learning / Sampling Models (Section 5, Appendices A.2 & C)**:
   - Diffeomorphic change-of-variables formula for Boltzmann negative entropy and the Monge-map
     JKO variational objective identity (`eq:noideaever`).
   - RKHS Maximum Mean Discrepancy (MMD) free energy and `TauCeti.interactionEnergy` bridge,
     infinite-width one-hidden-layer neural network population risk (`eq:wellspecified`), and
     $L$-smooth kernel DC decomposition (`MMDsect`).
   - Exact DC decompositions for Gaussian mixture negative log-densities (with uniformly bounded
     Hessian on the concave component) and squared distance to compact sets / von Mises–Fisher
     directional distributions (`appx:numillustration`), plus joint intended-domain non-vacuity
     witnesses on $\mathcal{P}_2(\mathbb{R}^d)$.

**Notes on scope and source discrepancies**:
- **Statement discrepancies**: Four minor statement discrepancies in `arXiv:2406.00502v3`
  (`assump:lojaciewicz`/`thm:objKL`, `lem:Frechetlocal`, `lem:generalgeoineq`, and
  `thm:closesubdiff`) are documented in `## Formalization Notes`, each accompanied by
  a formal counterexample on $\mathcal{P}_2(\mathbb{R})$ or $\mathcal{P}_2(\mathbb{R}^2)$ and a
  proof of the sharp statement.
- **Numerical pseudocode and empirical figures**: Algorithms 1 and 2 (`semiFBEulerFokPl` at
  `plain.tex:492` and `FBEulerFokPl` at `plain.tex:1598`) describe heuristic stochastic gradient
  (Adam) training of input-convex neural networks (ICNNs) using empirical particle samples, and
  Figure 1 (`fig:gaussianmixtureandvmF`, `plain.tex:559–587`) displays numerical simulation plots
  (Gaussian mixture samples, KL divergence curves, and von Mises–Fisher density estimates). While
  the exact variational JKO identity (`eq:noideaever`) and analytical potential decompositions
  (`appx:numillustration`) are formalized in full, the empirical SGD training loop and simulation
  plots are numerical heuristics rather than mathematical theorems.

---

## Module Map

| Module | Lines | Summary |
|:--- | ---: |:--- |
| `Papers/arxiv-2406.00502.lean` | 99 | Root export importing all 14 submodules |
| `Papers/arxiv-2406.00502/Defs.lean` | 1,488 | Core Wasserstein geometry, Brenier map API, strong/weak Fréchet subdifferentials, DC objective, semi FB Euler, stationarity, and standing assumptions |
| `Papers/arxiv-2406.00502/ConvexTransport.lean` | 836 | Transfer lemmas (`lem:transfer`), Brenier composition (`lem:optindentity`), subgradient growth (`gradquadraticgr`), Borel selector (`app:existenceborel`), and forward-step regularity (`lem:abscont`) |
| `Papers/arxiv-2406.00502/SubdiffCalculus.lean` | 1,211 | Fréchet subdifferential characterization (`thm:characFrechet`), tangent projection, local/global optimality (`lem:Frechetlocal`, `lem:suffiglobal`), sum rule (`lem:sumrule`), and critical-point necessity (`lem:critlocal`) |
| `Papers/arxiv-2406.00502/SemiFBEuler.lean` | 888 | JKO uniqueness and strong Fréchet optimality (`eq:Tmun1nu`), generalized geodesic inequality (`lem:generalgeoineq`), semi FB Euler existence, descent (`lem:descent`), and summable squared distances (`eq:finitesum`) |
| `Papers/arxiv-2406.00502/SubdiffGraph.lean` | 1,478 | Closedness of the Fréchet subdifferential graph (`thm:closesubdiff`) and sharpness counterexamples for l.s.c. and limit absolute continuity |
| `Papers/arxiv-2406.00502/SubdiffGraphSmooth.lean` | 520 | Compactly supported $C^\infty$ test-function graph closedness (`thm:closesubdiff`, `eq:weakconvergence`) |
| `Papers/arxiv-2406.00502/GeneralizedGeodesicCounterexample.lean` | 971 | 2D counterexample showing `lem:generalgeoineq` requires the strong Fréchet subdifferential |
| `Papers/arxiv-2406.00502/AsymptoticConvergence.lean` | 928 | Subsequential convergence of semi FB Euler iterates to critical points (`thm:asymptoticconvergence`) |
| `Papers/arxiv-2406.00502/NonAsymptoticRates.lean` | 484 | Non-asymptotic $O(1/\sqrt{N})$ rates for Wasserstein gradient mapping (`thm:gradientmapping`) and Fréchet subdifferential distance (`thm:frechetnonasymp`) |
| `Papers/arxiv-2406.00502/LojasiewiczRates.lean` | 998 | Sequence rate lemma (`lem:skp1`) and objective/Wasserstein convergence rates under the Wasserstein Łojasiewicz inequality (`thm:objKL`, `thm:wassKL`) |
| `Papers/arxiv-2406.00502/SublevelCounterexample.lean` | 771 | 1D counterexample proving necessity of the shifted sub-optimality threshold $\mathcal{F}(\mu_0) - \mathcal{F}^* < r_0$ in `thm:objKL` |
| `Papers/arxiv-2406.00502/EntropyCalculations.lean` | 645 | Diffeomorphic entropy change & ICNN JKO identity (`eq:noideaever`), and Gibbs KL / log-Sobolev Łojasiewicz specialization (`rmk:connectionLojaLSI`) |
| `Papers/arxiv-2406.00502/Applications.lean` | 999 | MMD free energy, infinite-width 1-hidden-layer neural network loss (`eq:wellspecified`), and $L$-smooth kernel DC decomposition (`MMDsect`) |
| `Papers/arxiv-2406.00502/SamplingModels.lean` | 1,486 | Gaussian mixture & distance-to-sphere vMF DC decompositions (`appx:numillustration`) and joint intended-domain non-vacuity witnesses |

Additionally, `PaperLib/MeasureTheory/Constructions/FedererMorse.lean` (812 lines) formalizes
the one-point compactification Borel $\sigma$-algebra and the Federer–Morse Borel measurable
section theorem used in `ConvexTransport.lean`.

---

## Paper-to-Lean Result Index

All Lean identifiers below live in `namespace Papers.arxiv_2406_00502`.

| Paper Label (`plain.tex`) | Description | Lean Declaration(s) |
|:--- |:--- |:--- |
| `eq:mainoptproblem` | Wasserstein DC objective $\mathcal{F} = \mathcal{G} - \mathcal{H} + \mathscr{H}$ | `dcObjective`, `potentialFunctional` (`Defs.lean`) |
| `def:generalgeo` | Convexity along generalized geodesics | `IsConvexAlongGeneralizedGeodesics` (`Defs.lean`) |
| `eq:jkoscheme` | JKO proximal operator | `jko`, `jkoStep` (`Defs.lean`) |
| `eq:semiFBEuler` | Semi Forward-Backward Euler scheme | `IsSemiFBEulerSeq`, `forwardStep` (`Defs.lean`) |
| `assum_main` | Standing assumptions on $G, H, \mathscr{H}, \eta_0$ | `MainProblemAssumptions` (`Defs.lean`) |
| `subsect:optcharac` | Critical points $0 \in \partial_F^-(\mathcal{G} + \mathscr{H})(\mu^*) - \nabla_W \mathcal{H}(\mu^*)$ | `IsCriticalPoint` (`Defs.lean`) |
| `assump:measurable` | Measurable Euclidean subgradient selector $S(x) \in \partial H(x)$ | `IsSubgradSelector`, `IsMeasurableSelector` (`Defs.lean`) |
| `lem:descent` (`eq:secondinequality`) | One-step descent inequality for semi FB Euler | `descent_lemma` (`SemiFBEuler.lean`) |
| `assum:extra` | Differentiable convex part $S = \nabla H$ | `eq_gradient_of_contDiff_isSubgradSelector`, `isMeasurableSelector_of_contDiff_isSubgradSelector` (`SemiFBEuler.lean`) |
| `thm:asymptoticconvergence` | Subsequential convergence to critical points | `asymptotic_convergence`, `asymptotic_convergence_of_tendsto_subseq` (`AsymptoticConvergence.lean`) |
| `thm:gradientmapping` | $O(1/\sqrt{N})$ rate for Wasserstein gradient mapping | `gradient_mapping_rate`, `gradient_mapping_rate_explicit` (`NonAsymptoticRates.lean`) |
| `assmption:HHessian` | Uniformly bounded Hessian / $L_H$-Lipschitz $\nabla H$ | `HasUniformlyBoundedHessian` (`Defs.lean`) |
| `thm:frechetnonasymp` | $O(1/\sqrt{N})$ rate for $\mathrm{dist}(0, \partial_F^- \mathcal{F}(\mu_n))$ | `frechet_subdiff_rate`, `frechet_subdiff_rate_explicit` (`NonAsymptoticRates.lean`) |
| `assump:lojaciewicz` | Wasserstein Łojasiewicz inequality | `SatisfiesWassersteinLojasiewicz`, `zeroZeroPow` (`Defs.lean`) |
| `rmk:connectionLojaLSI` | Gibbs KL free energy & log-Sobolev inequality ($\theta = 1/2$) | `dcObjective_boltzmannEntropy_sub_eq_klDiv`, `isGLB_dcObjective_boltzmannEntropy`, `gradient_log_density_ratio_gibbs`, `klDiv_le_fisherInfo_of_logSobolev`, `kl_objective_lojasiewicz_convergence` (`EntropyCalculations.lean`) |
| `thm:objKL` | Finite-step, linear, and sublinear objective convergence rates | `objective_lojasiewicz_convergence` (`LojasiewiczRates.lean`); sharpness counterexample `exists_counterexample_objKL_sublevel_threshold` (`SublevelCounterexample.lean`) |
| `thm:wassKL` | Cauchy convergence & Wasserstein distance convergence rates | `wasserstein_lojasiewicz_convergence` (`LojasiewiczRates.lean`) |
| `eq:noideaever` | Diffeomorphic entropy change & ICNN JKO objective | `boltzmannEntropy_map_diffeo`, `det_fderiv_gradient_nonneg_of_convexOn`, `jko_pushforward_boltzmann_objective_eq` (`EntropyCalculations.lean`) |
| `lem:transfer` | Measure pushforward change-of-variables lemmas | `transfer_lemma_lintegral`, `transfer_lemma`, `transfer_lemma_bounded` (`ConvexTransport.lean`) |
| `lem:optindentity` | Brenier optimal transport map composition $T_\nu^\mu \circ T_\mu^\nu = \mathrm{id}$ | `optimalTransportMap_comp_self_ae` (`ConvexTransport.lean`) |
| `thm:characFrechet` | Optimal-transport characterization of $\partial_F^- \varphi(\mu)$ | `mem_frechetSubdiff_iff_forall_optimalTransportMap` (`SubdiffCalculus.lean`) |
| `gradquadraticgr` (`eq:Squadratic`) | Quadratic growth & $L^2(\mu)$ bound for convex subgradients | `norm_sq_subgradSelector_quadraticGrowth`, `memLp_two_of_isMeasurableSelector` (`ConvexTransport.lean`) |
| `lem:Frechetlocal` | Local minimizers in $\mathrm{dom}(\varphi)$ are Fréchet stationary | `isFrechetStationaryPoint_of_isLocalMinimizer`; sharpness counterexample `exists_isLocalMinimizer_not_isFrechetStationaryPoint` (`SubdiffCalculus.lean`) |
| `lem:suffiglobal` | Fréchet stationary points of geodesically convex functions are global minimizers | `isGlobalMinimizer_of_isFrechetStationaryPoint`, `IsAbsCont.isGlobalMinimizer_of_isFrechetStationaryPoint` (`SubdiffCalculus.lean`) |
| `lem:critlocal` | Local minimizers of $\mathcal{F}$ are critical points | `isCriticalPoint_of_isLocalMinimizer` (`SubdiffCalculus.lean`) |
| `lem:sumrule` (`eq:sumrule`) | Fréchet subdifferential sum rule with Wasserstein gradient | `frechetSubdiff_add_subset`, `frechetSubdiff_add_eq_of_isWassersteinGradient` (`SubdiffCalculus.lean`) |
| `lem:abscont` (`eq:Tmunnu`) | Absolute continuity of $(I + \eta S)_{\#}\mu$ & optimal map identity | `isAbsCont_forwardStep`, `optimalTransportMap_forwardStep_ae_eq` (`ConvexTransport.lean`) |
| `lem:generalgeoineq` | Generalized geodesic subgradient inequality | `generalizedGeodesic_subgradient_ineq` (`SemiFBEuler.lean`); weak-subdifferential counterexample `exists_counterexample_weak_generalizedGeodesic_subgradient_ineq` (`GeneralizedGeodesicCounterexample.lean`) |
| `app:existenceborel` | Existence of Borel measurable convex subgradient selectors | `exists_isMeasurableSelector_of_convex` (`ConvexTransport.lean`) |
| `MMDsect` (`eq:wellspecified`) | MMD free energy, 1-hidden-layer NN risk, and $L$-smooth kernel DC split | `half_mmd_sq_eq_free_energy`, `IsWellSpecifiedNN.nnPopulationLoss_eq`, `mmd_free_energy_eq_reg_dc` (`Applications.lean`) |
| `eq:Tmun1nu` | Strong Fréchet optimality condition for JKO updates | `jko_optimalTransportMap_mem_strongFrechetSubdiff`, `jko_optimalTransportMap_mem_frechetSubdiff` (`SemiFBEuler.lean`) |
| `eq:finitesum` | Summability of squared iterate distances $\sum_n W_2^2(\mu_n, \mu_{n+1}) < \infty$ | `summable_step_integral`, `summable_dist_sq` (`SemiFBEuler.lean`) |
| `thm:closesubdiff` (`eq:weakconvergence`) | Closedness of Fréchet subdifferential graph under $W_2 \times \text{weak-}L^2$ convergence | `mem_frechetSubdiff_of_tendsto_weak` (`SubdiffGraph.lean`), `mem_frechetSubdiff_of_tendsto_weak_smoothCompact` (`SubdiffGraphSmooth.lean`); sharpness counterexamples `exists_counterexample_closesubdiff_without_lsc`, `exists_counterexample_closesubdiff_without_isAbsCont` (`SubdiffGraph.lean`) |
| `lem:skp1` (`eq:descentsk`) | Asymptotic rates for nonincreasing nonnegative sequences | `nonincreasing_seq_rate`, `nonincreasing_seq_rate_zero`, `nonincreasing_seq_rate_Ioc`, `nonincreasing_seq_rate_gt_one` (`LojasiewiczRates.lean`) |
| `appx:numillustration` | Gaussian mixture & distance-to-sphere vMF DC decompositions | `gaussianMixtureNegLog_eq_sub`, `hasUniformlyBoundedHessian_gmSecondDC`, `distSqToSet_eq_sub_distSetSecondDC`, `vmfPotential_eq_sub`, `not_contDiff_one_vmfSecondDC` (`SamplingModels.lean`) |
