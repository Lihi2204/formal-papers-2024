# Killing versus branching: Unexplored facets of diffusive relaxation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of P. Garbaczewski and M. Żaba, *Killing versus branching: Unexplored facets of diffusive relaxation*, `arXiv:2403.07164v1` (DOI: `10.1103/PhysRevE.110.014127`).

## Formalization Notes

The following typographical sign discrepancies appear in `killingbranching.tex` (`arXiv:2403.07164v1`) and are resolved with explicit counterexamples and corrected theorems in the Lean 4 formalization:

1. **Overall sign in the exponential similarity relation (Section I.B, Equation (14), `killingbranching.tex`, line 134)**
   - **Source text**:
     $$H = e^{\phi} L^* e^{-\phi} = -\frac{1}{2}\Delta + \mathcal{V}$$
     where $L^* \rho = \frac{1}{2}\Delta \rho - \nabla \cdot (b \rho)$ with $b = -\nabla \phi$ and $H \Psi = -\frac{1}{2}\Delta \Psi + \mathcal{V} \Psi$ (Equations (2) and (4)).
   - **Note**: Conjugating $L^*$ by $e^{-\phi}$ yields $e^{\phi} L^*(e^{-\phi} f) = \frac{1}{2}\Delta f - \mathcal{V} f = -H f$, consistent with $\partial_t \rho = L^* \rho \iff \partial_t \Psi = -H \Psi$ under $\rho = e^{-\phi} \Psi$ (Equations (3)–(4)).
   - **Counterexample and formalization**: For $\phi(x) = 0$ ($b = 0$, $\mathcal{V} = 0$) and $f(x) = x^2$ at $x = 0$, $e^{\phi(0)} L^*(e^{-\phi} f)(0) = \frac{1}{2} f''(0) = 1$, whereas $(H f)(0) = -\frac{1}{2} f''(0) = -1$. Formalized in `Papers.arxiv_2403_07164.eq14_literal_positive_sign_false` and proved in corrected form $e^{\phi(x)} L^*(e^{-\phi} f)(x) = -H f(x)$ in `Papers.arxiv_2403_07164.exp_mul_fokkerPlanckOp1D_exp_neg_mul` (`Papers/arxiv_2403_07164/FokkerPlanck.lean`).

2. **Sign of the Laplacian term in the normalized-density evolution equation (Section II.B, Equation (26), `killingbranching.tex`, line 300)**
   - **Source text**:
     $$\partial_t \rho = \frac{1}{K(t)}\partial_t k(x, t) - k(x, t)\frac{\partial_t K(t)}{K^2(t)} = -\frac{1}{2}\Delta \rho - [\mathcal{V} + \mathcal{K}]\rho$$
     for $\rho(x, t) = k(x, t) / K(t)$ and $\mathcal{K}(t) = \partial_t \ln K(t)$.
   - **Note**: Since $\partial_t k(x, t) = -H_x k(x, t) = +\frac{1}{2}\Delta k(x, t) - \mathcal{V}(x) k(x, t)$ (Equation (4), line 55), dividing by $K(t) > 0$ yields $+\frac{1}{2}\Delta \rho - [\mathcal{V} + \mathcal{K}]\rho$ rather than $-\frac{1}{2}\Delta \rho - [\mathcal{V} + \mathcal{K}]\rho$.
   - **Counterexample and formalization**: At $(x, t) = (0, 1)$, $\partial_{xx} \rho_{\mathrm{harm}}(0, 1) < 0$, so $-\frac{1}{2}\partial_{xx}\rho_{\mathrm{harm}}(0, 1) > 0 > \frac{1}{2}\partial_{xx}\rho_{\mathrm{harm}}(0, 1)$. Formalized in `Papers.arxiv_2403_07164.eq26_literal_minus_laplacian_false` and proved in corrected form $\partial_t \rho_{\mathrm{harm}}(x, t) = \frac{1}{2}\partial_{xx}\rho_{\mathrm{harm}}(x, t) - (\mathcal{V}(x) + \mathcal{K}(t))\rho_{\mathrm{harm}}(x, t)$ in `Papers.arxiv_2403_07164.harmonicNormalizedDensity_pde` (`Papers/arxiv_2403_07164/HarmonicKernel.lean`).

## Source & Attribution

- **Title**: *Killing versus branching: Unexplored facets of diffusive relaxation*
- **Author(s)**: P. Garbaczewski, M. Zaba
- **Copyright**: Copyright © 2024 P. Garbaczewski, M. Zaba (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.07164 (`arXiv:2403.07164v1`); DOI: https://doi.org/10.1103/PhysRevE.110.014127; Phys. Rev E 110 (1), 014127 , (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, operator similarity transformations, Lagrangian action identities, Feynman–Kac integral kernel formulas, partial differential equations, asymptotic relaxation limits, small-time series expansions, discrete-time branching–killing offspring laws, discrete Feynman–Kac expectation semigroups, and coarse-grained trajectory-counting identities in Sections I–III of `killingbranching.tex` (`arXiv:2403.07164v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms. Numerical Monte Carlo plots in Section III (Figures 1–8) illustrate the analytical formulas formalized here.

Two typographical sign discrepancies in `killingbranching.tex` (Equations (14) and (26)) are documented with compiling counterexamples and sharp corrected theorems in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2403_07164.lean`](Papers/arxiv_2403_07164/): Top-level umbrella re-exporting all formalization modules.
- [`Papers/arxiv_2403_07164/FokkerPlanck.lean`](Papers/arxiv_2403_07164/FokkerPlanck.lean): Section I (Equations (2)–(18)): forward Fokker–Planck generator $L^*$ on $\mathbb{R}^d$ and $\mathbb{R}$, osmotic/current velocities and continuity equation, stationary Gibbs–Boltzmann equilibrium, Doob ground-state similarity transformation, operator factorization $L^* = \frac{1}{2}(\nabla - b)^2 - \mathcal{V}$, Euclidean Lagrangian action decomposition, and shifted harmonic / infinite-well ground states.
- [`Papers/arxiv_2403_07164/HarmonicKernel.lean`](Papers/arxiv_2403_07164/HarmonicKernel.lean): Section II.A–C (Equations (19)–(30)): Mehler harmonic Feynman–Kac kernels $k_0$ and $k$ (connected to `Real.mehlerKernel`), Ornstein–Uhlenbeck transition density (connected to `ProbabilityTheory.ornsteinUhlenbeckVar` and `ProbabilityTheory.gaussianPDFReal`), origin-released profile $K(x)$, total mass integral $K(t) = \sqrt{2/(1 + e^{-2t})}$, normalized density $\rho(x, t)$ with compensating killing rate $\mathcal{K}(t) = (e^{2t} + 1)^{-1}$, quasi-stationary Gaussian limit, and small-$t$ Taylor expansion $1 + t/2 - t^2/8 + O(t^3)$.
- [`Papers/arxiv_2403_07164/AbsorbingInterval.lean`](Papers/arxiv_2403_07164/AbsorbingInterval.lean): Section II.D (Equations (32)–(40)): Dirichlet absorbing-boundary heat kernel $k_0^{\mathrm{int}}$ and tamed kernel $k^{\mathrm{int}}$ on $(-1, 1)$, odd-mode Fourier sine expansion at $y = 0$, large-time profile $\cos(\pi x / 2)$, mode integrals, total mass $K^{\mathrm{int}}(t)$ with limits $\lim_{t \to \infty} K^{\mathrm{int}}(t) = 4/\pi$ and $\lim_{t \to 0^+} K^{\mathrm{int}}(t) = 1$, and quasi-stationary density $\frac{\pi}{4}\cos(\pi x / 2)$.
- [`Papers/arxiv_2403_07164/BranchingDiffusion.lean`](Papers/arxiv_2403_07164/BranchingDiffusion.lean): Section III.A–B (and Equations (30)–(31)): mutually exclusive per-step killing and cloning probabilities, ternary offspring probability measures on $\mathbb{N}$ with unified expected offspring multiplicity $1 - \delta t\,\mathcal{V}(x)$, discrete Feynman–Kac branching–killing expectation semigroup, short-time growth factors at the origin, and coarse-grained spatial histogram mass conservation.
