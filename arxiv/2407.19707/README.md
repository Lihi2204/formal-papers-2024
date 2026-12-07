# Neural networks for bifurcation and linear stability analysis of steady states in partial differential equations (`arXiv:2407.19707`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical equations, finite-difference discretizations, neural-network formulations, and perturbative linear-stability asymptotics from Shahab and Susanto (2024).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing the source preprint (`arXiv:2407.19707`).

### 1. Second-order asymptotic eigenfunction `w₂` for the 1D viscous Burgers equation

- **Source location**: Appendix A (second-order Burgers asymptotic equation for $(\lambda_2, w_2)$).
- **Source statement**: For the second-order inhomogeneous problem $\mathcal{L} w_2 = f_2$ with $\mathcal{L} = -\frac{\pi^2}{4} - \frac{d^2}{dx^2}$, mixed boundary conditions $w_2'(0) = w_2(1) = 0$, and forcing
  $$f_2(x) = \left(1 - \lambda_1 - (1 - x) \frac{d}{dx}\right) w_1(x) - \left(\frac{1}{2}(1 - x)^2 + \lambda_2 - \frac{1}{6}(1 - x)^3 \frac{d}{dx}\right) w_0(x)$$
  evaluated at $\lambda_1 = \frac{3}{2}$, $\lambda_2 = -\frac{1}{3}$, $w_0(x) = \cos(\pi x / 2)$, and the first-order solution $w_1$ from Appendix A, the second-order equation writes
  $$w_2 = \sum_{j=1}^{2} K_j \sin\!\left(\frac{(2j-1)\pi x}{2}\right) + L_j \cos\!\left(\frac{(2j-1)\pi x}{2}\right)$$
  for some constants $K_j$ and $L_j$.
- **Note**: No choice of constants $K_1, K_2, L_1, L_2 \in \mathbb{R}$ makes that finite two-mode combination satisfy $\mathcal{L} w_2 = f_2$ on $[0, 1]$. Explicitly:
  - The $j = 1$ terms lie in $\ker \mathcal{L}$, while the $j = 2$ terms are eigenfunctions of $\mathcal{L}$ with eigenvalue $2 \pi^2$:
    $$\mathcal{L}\!\left(\sum_{j=1}^{2} K_j \sin\!\left(\frac{(2j-1)\pi x}{2}\right) + L_j \cos\!\left(\frac{(2j-1)\pi x}{2}\right)\right) = 2\pi^2 \left(K_2 \sin\!\left(\frac{3\pi x}{2}\right) + L_2 \cos\!\left(\frac{3\pi x}{2}\right)\right).$$
  - Since $\sin(\pi/2) = 1$, $\sin(3\pi/2) = -1$, and $\cos(\pi/2) = \cos(3\pi/2) = 0$, every function $g = \mathcal{L} w$ produced by the two-mode ansatz satisfies the linear constraint $g(1/3) + g(1) = 0$.
  - On the other hand, expanding $f_2$ (`burgersAsympRhs2`) shows $f_2(1) = 0$ whereas
    $$f_2(1/3) = \frac{7\pi}{648} + \sqrt{3}\left(\frac{1}{48} - \frac{1}{4\pi^2}\right) > 0,$$
    so $f_2(1/3) + f_2(1) > 0$. Moreover, $f_2$ has polynomial-modulated $\sin(\pi x/2)$ and $\cos(\pi x/2)$ terms of degree up to $3$, requiring polynomial-modulated fundamental-frequency modes (or an infinite Fourier series in $\cos((2j-1)\pi x/2)$) rather than a finite sum of $j = 1, 2$ modes. Note also that the eigenvalue coefficient $\lambda_2 = -1/3$ in Appendix A is unaffected and holds identically by Fredholm solvability (`burgersAsymp_solvability_j2`).
- **Lean counterexample**: `Papers.arxiv_2407_19707.not_exists_burgersAsympW2_twoMode` and `Papers.arxiv_2407_19707.not_exists_burgersAsympW2_twoMode_scalars` in [BurgersAsymptotics.lean](Papers/arxiv_2407_19707/BurgersAsymptotics.lean) prove under standard Lean axioms that no $(K, L)$ or $(K_1, K_2, L_1, L_2)$ solves $\mathcal{L} w_2 = f_2$ on $[0, 1]$.
- **Amended formalization**: `Papers.arxiv_2407_19707.burgersAsympW2` in [BurgersAsymptotics.lean](Papers/arxiv_2407_19707/BurgersAsymptotics.lean) gives the exact smooth polynomial-trigonometric solution
  $$w_2(x) = A_2(x)\sin\!\left(\frac{\pi x}{2}\right) + B_2(x)\cos\!\left(\frac{\pi x}{2}\right),$$
  where
  $$A_2(x) = \left(-\frac{1}{\pi^3} + \frac{1}{6\pi}\right) + \left(\frac{1}{\pi^3} - \frac{1}{3\pi}\right)x + \frac{1}{4\pi}x^2 - \frac{1}{12\pi}x^3,$$
  $$B_2(x) = \left(\frac{1}{2\pi^2} - \frac{1}{12}\right)x + \left(-\frac{1}{4\pi^2} + \frac{1}{4}\right)x^2 - \frac{5}{24}x^3 + \frac{5}{96}x^4,$$
  together with `burgersAsympW2_op_eq` ($\mathcal{L} w_2 = f_2$ everywhere on $\mathbb{R}$), `burgersAsympW2_bc` ($w_2'(0) = w_2(1) = 0$), `burgersAsympW2_add_hom_op_eq`, `burgersAsympW2_add_hom_bc` (the full one-parameter family $w_2 + L_1 w_0$), and `burgersAsymp_residual_bound` (uniform $\mathcal{O}(c^3)$ eigenvalue-problem residual bound on $[0, 1] \times [0, 1]$).

## Source & Attribution

- **Title**: *Neural networks for bifurcation and linear stability analysis of steady states in partial differential equations*
- **Author(s)**: Muhammad Luthfi Shahab, Hadi Susanto
- **Copyright**: Copyright © 2024 Muhammad Luthfi Shahab, Hadi Susanto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.19707 (`arXiv:2407.19707v4`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):
  - **Section 2 (Bratu and viscous Burgers equations, bifurcations, and linear stability)**: Exact 1D and $d$-dimensional steady-state and time-dependent PDE residuals, the 1D Bratu analytic family `u_ω(x)` and parameter curve `C(ω) = 8ω² / cosh² ω`, sharp turning-point enclosures (`1.19967 < ω* < 1.19968`, `3.5138 < C* < 3.5139`), 1D Bratu analytic-family multiplicity classification, exact 1D viscous Burgers steady states under both Dirichlet (`u(0) = ρ, u(1) = 0`) and mixed Neumann–Dirichlet (`u'(0) = -φ, u(1) = 0`) boundary conditions, exact turning-point correspondence `φ(ν, 2ν²ω²) = (ν/4) C(ω)` and mixed-BC analytic-family multiplicity theorem, linearized PDE variations, exponential-mode reduction, and Rayleigh quotients.
  - **Section 3 (Finite difference method)**: Uniform-grid centered first- and second-difference stencils bridged to discrete 1D and 2D Dirichlet Laplacians, 1D and 2D Bratu discrete residual systems and exact Fréchet Jacobians with unknown counts `(n - 1)` (`99` at `n = 100`) and `(n - 1)²` (`9801` at `n = 100`), 1D viscous Burgers discrete systems with Dirichlet and forward-difference mixed boundary conditions, and $O(h^2)$ / $O(h)$ truncation consistency bounds.
  - **Section 4 & Section 5 architecture counts (Neural network methods)**: $C^\infty$ smoothness for `tanh`, `sigmoid`, and Gaussian activations, two-hidden-layer realization formula, uniform-hidden-layer parameter count `(p + 1) q + (l - 1)(q + 1) q + (q + 1)` with exact Section 5 counts (`46`, `151`, `1341`), NN1 collocation loss, exact sinusoidal and polynomial Dirichlet boundary-enforcing multipliers reducing `nn1Loss` to interior physics loss, NN2 pseudo-arclength continuation predictor/corrector system and fold-continuation witness, NN3 Rayleigh quotient $O(h^2)$ composite trapezoidal convergence and loss optimality, and Sturm–Liouville nodeless ground-state maximality.
  - **Appendix A (Asymptotic linear stability expansions)**: Complete 1D Bratu expansion through $\mathcal{O}(\omega^4)$ with uniform $\mathcal{O}(\omega^6)$ residual bound, viscous Burgers scaling reduction to $\nu = 1$, 1D mixed-BC Burgers expansion through $\mathcal{O}(c^2)$ with uniform $\mathcal{O}(c^3)$ residual bound, refutation of the two-mode ansatz in Appendix A for the second-order eigenfunction `w₂`, and the repaired exact polynomial-trigonometric `w₂` solving both the ODE and mixed boundary conditions.
- **Out of scope / unformalized**:
  - Global uniqueness and non-existence among arbitrary $C^2$ 1D boundary-value solutions outside the closed-form analytic families (`bratuAnalyticSol1D`, `burgersAnalyticSolDirichlet`, `burgersAnalyticSolMixed`).
  - Empirical MATLAB R2022b / `fsolve` Levenberg–Marquardt optimization experiments, wall-clock runtime comparisons, and Section 5 numerical tables/plots (Table 1, Figs. 4–12).
  - Unproved empirical claims in Section 2.1 and Section 5.2 concerning 2D Bratu multiplicity, turning-point value $C^* \approx 6.808124423$, and sharp-gradient profiles, for which no analytic solution or proof is given in the paper.

## Module Structure

| Paper section | Source references | Lean module |
|:--- |:--- |:--- |
| Sections 2.1–2.2 (Bratu PDE, 1D multiplicity, stability) | Section 2, Eqs. (1), (3), (4), (7), (8) | [SteadyStates.lean](Papers/arxiv_2407_19707/SteadyStates.lean) |
| Sections 2.3–2.4 (Viscous Burgers PDE, BCs, stability) | Sections 2.3–2.4, Eqs. (10), (11), (13), (14), (16), (19), (20) | [Burgers.lean](Papers/arxiv_2407_19707/Burgers.lean) |
| Section 3 (Finite difference discretizations & consistency) | Section 3, Eqs. (21), (22), (25), (27) | [FiniteDifference.lean](Papers/arxiv_2407_19707/FiniteDifference.lean) |
| Section 4 & Section 5 counts (NN1, NN2, NN3, Sturm–Liouville) | Sections 4.1–4.3, Eqs. (31), (35), (36), (44), (46), (48), (50); Section 5 | [NeuralNetworks.lean](Papers/arxiv_2407_19707/NeuralNetworks.lean) |
| Appendix A, part 1 (1D Bratu asymptotic expansion) | Appendix A, Eqs. (A.2), (A.4), (A.6), (A.7) | [Asymptotics.lean](Papers/arxiv_2407_19707/Asymptotics.lean) |
| Appendix A, part 2 (1D Burgers scaling, asymptotics, repaired `w₂`) | Appendix A (Burgers scaling reduction, asymptotic expansion, and orders 0–2) | [BurgersAsymptotics.lean](Papers/arxiv_2407_19707/BurgersAsymptotics.lean) |
| Umbrella export & cross-module bridges | Sections 2–5 & Appendix A | [Umbrella.lean](Papers/arxiv_2407_19707/Umbrella.lean) |
