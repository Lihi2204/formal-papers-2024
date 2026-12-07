# Can Neural Networks learn Finite Elements? (`arXiv:2405.06488v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, and theorems from Julia Novo and Eduardo Terrés, *"Can Neural Networks learn Finite Elements?"*, `arXiv:2405.06488v2` (`NN_fem_v_final_3.tex`).

## Formalization Notes

All references below are to the compiled LaTeX source `NN_fem_v_final_3.tex` (`arXiv:2405.06488v2`) of Julia Novo and Eduardo Terrés, *"Can Neural Networks learn Finite Elements?"*.

### 1. Sign of the Diffusion Bracket in Equations (9) and (10)

- **Source location**: Section 2, Equation (9) (lines 237–241) and Equation (10) (lines 248–253).
- **Note**: For an interior node $x_i$ ($i \in \{1, \dots, N-1\}$) with cell lengths $h_{i-1} = x_i - x_{i-1}$ and $h_i = x_{i+1} - x_i$, the discrete bracket
  $$-\frac{1}{h_{i-1}} F(x_{i-1}) + \left(\frac{1}{h_{i-1}} + \frac{1}{h_i}\right) F(x_i) - \frac{1}{h_i} F(x_{i+1})$$
  equals $(K \mathbf{u})_i$, the $i$-th row of the stiffness matrix $K$ in Equation (5) (which already carries the minus sign from integrating $-\int_0^1 u'' v \, dx = \int_0^1 u' v' \, dx$). Since the discrete system is $(\varepsilon K + C)\mathbf{u} = \mathbf{f}$, multiplying this bracket by $-\varepsilon$ instead of $+\varepsilon$ gives $-\varepsilon (K\mathbf{u})_i + (C\mathbf{u})_i - f_i = -2\varepsilon (K\mathbf{u})_i$ at the finite element solution $F = u_h$ (and similarly $-2\varepsilon (K\mathbf{u}^s)_i$ at the SUPG solution $F = u_h^s$ on a uniform partition). Because $K$ is symmetric positive definite and $\mathbf{u} \neq 0$, $\mathbf{u}^s \neq 0$ for every $N \ge 2$ and $\varepsilon > 0$, the literal displayed sums are strictly positive at $u_h$ and $u_h^s$ rather than vanishing.
- **Formalization**:
  - Literal displayed formulas: `Papers.arxiv_2405_06488.paperLiteralGalerkinCost` and `Papers.arxiv_2405_06488.paperLiteralSupgCost` in `Papers/arxiv_2405_06488/CostAnalysis.lean`.
  - Compiling counterexamples under all standing assumptions ($N \ge 2$, strict partition $\tau_N$ of $[0, 1]$, $\varepsilon > 0$): `paperLiteralGalerkinCost_galerkinFEFun_pos`, concrete witness `paperLiteralGalerkinCost_uniformTwo_pos` ($N = 2$, uniform partition, $\varepsilon = 1/10$), `paperLiteralSupgCost_uniformPartition_supgFEFun_pos`, and concrete witness `paperLiteralSupgCost_uniformTwo_pos` ($N = 2$, uniform partition, $\varepsilon = 1/1000$).
  - Amended formulations (`+\varepsilon` multiplying `discreteDiffusionBracket`): `Papers.arxiv_2405_06488.galerkinCost` and `Papers.arxiv_2405_06488.supgCost`, proved to vanish if and only if $F$ agrees with $u_h$ (respectively $u_h^s$) at all nodes $x_0, \dots, x_N$ (`galerkinCost_eq_zero_iff`, `supgCost_eq_zero_iff`).

### 2. Right-Hand-Side Load Term in Equation (10) on Non-Uniform Partitions

- **Source location**: Section 2, Equation (10) (lines 248–253).
- **Note**: For the Brooks–Hughes SUPG formulation (Brooks & Hughes, *Comput. Methods Appl. Mech. Engrg.* 32, 1982, pp. 199–259) of $-\varepsilon u'' + u' = 1$ with stabilization parameter $\delta_k = h_k / 2$ on $(x_k, x_{k+1})$, testing the residual $-\varepsilon u_h'' + u_h' - 1$ against $\phi_i + \delta_k \phi_i'$ on each cell yields the upwind matrix $(\varepsilon K + C^{\mathrm{up}})\mathbf{u}^s = \mathbf{f}^{\mathrm{SUPG}}$ with right-hand side
  $$f_i^{\mathrm{SUPG}} = \int_0^1 \phi_i(x)\,dx + \sum_{k=0}^{N-1} \delta_k \int_{x_k}^{x_{k+1}} \phi_i'(x)\,dx = \frac{h_{i-1} + h_i}{2} + \frac{h_{i-1}}{2} - \frac{h_i}{2} = h_{i-1}.$$
  Equation (10) retains the symmetric Galerkin load $\frac{1}{2}(h_{i-1} + h_i)$ instead of $h_{i-1}$. On every uniform partition ($h_{i-1} = h_i = 1/N$, as in all numerical experiments of Section 3), the two loads coincide identically; on a non-uniform partition ($h_{i-1} \neq h_i$), the true SUPG solution $u_h^s$ does not annihilate the symmetric-load cost functional.
- **Formalization**:
  - Consistent SUPG variational formulation and nodal load $h_{i-1}$: `Papers.arxiv_2405_06488.supgBilin`, `Papers.arxiv_2405_06488.supgRhsFunctional`, `Papers.arxiv_2405_06488.supgLoadVector`, and `Papers.arxiv_2405_06488.supgFESolution` in `Papers/arxiv_2405_06488/SUPG.lean`.
  - Uniform-partition coincidence: `supgLoadVector_uniformPartition`, `upwindGalerkinCoeffVec_uniformPartition_eq_supgCoeffVec`, and `supgCost_uniformPartition_eq_uniformSupgCost`.
  - Compiling non-uniform counterexample (`x = ![0, 1/3, 1]`): `supgLoadVector_nonuniformTwo_ne_loadVector`, `supgCoeffVec_nonuniformTwo_ne_upwindGalerkinCoeffVec`, and `uniformSupgCost_nonuniformTwo_supgFEFun_pos`.

## Source & Attribution

- **Title**: *Can Neural Networks learn Finite Elements?*
- **Author(s)**: Julia Novo, Eduardo Terrés
- **Copyright**: Copyright © 2024 Julia Novo, Eduardo Terrés (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.06488 (`arXiv:2405.06488v2`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems in `Papers.arxiv_2405_06488` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized mathematical content (Sections 2–3)**:
  - Steady 1D convection–diffusion boundary value problem $-\varepsilon u'' + u' = 1$ on $(0, 1)$ with $u(0) = u(1) = 0$ ($\varepsilon > 0$), weak formulation in $H_0^1(0, 1)$, Lax–Milgram existence and uniqueness, closed-form classical solution $u_\varepsilon(x) = x - (e^{(x-1)/\varepsilon} - e^{-1/\varepsilon})/(1 - e^{-1/\varepsilon})$, classical-to-weak equivalence, and singular-perturbation convergence to the reduced limit $G(x) = x$ with $L^2(0, 1)$ squared error strictly below $\varepsilon / 2$.
  - Strict subdivisions $\tau_N = \{0 = x_0 < x_1 < \dots < x_N = 1\}$, nodal Lagrange hat basis $\{\phi_i\}_{i=1}^{N-1}$, three-neuron ReLU representation of $\phi_i$, three-layer FEM-mimicking ReLU neural network (Definition 1, $9(N-1)$ parameters), exact reproduction $F \equiv u_h$ (Proposition 1), positive-homogeneity rescaling invariance $(\alpha W^{[2]}, \alpha b^{[2]}, \alpha^{-1} W^{[3]})$, free-breakpoint piecewise linearity, and complete characterization of the fixed-hidden-layer function space (Equation (11)).
  - Conforming linear finite element subspace $V_h \subset H_0^1(0, 1)$ of dimension $N - 1$, standard Galerkin approximation $u_h$, Céa quasi-optimality, tridiagonal linear system $(\varepsilon K + C)\mathbf{u} = \mathbf{f}$, Brooks–Hughes SUPG stabilized approximation $u_h^s \in V_h$ with cellwise parameter $\delta_k = h_k / 2$, and upwind tridiagonal assembly.
  - Discrete PDE cost functionals (Equations (9) and (10)), $L^2$ parameter regularization $\beta \|w\|^2$, nodal blindness and zero-cost off-node oscillations in free-hidden networks vs. unique recovery under fixed hidden-layer parameters, and the inviscid-limit SUPG cost $\mathrm{Cost}(G) = 1$.
  - Two statement discrepancies in the displayed cost equations (9) and (10) are analyzed with compiling counterexamples and amended formulations in `## Formalization Notes`.
- **Empirical training trajectories and plots**: Section 3 also reports numerical gradient-descent experiments (Figures 1–9 and Tables 1–2) illustrating optimizer behavior across step counts and learning rates; those experimental curves are numerical simulations rather than mathematical theorems and are not formalized.

## Module Map

- [`Papers/arxiv_2405_06488.lean`](Papers/arxiv_2405_06488/): Top-level umbrella module importing all submodules below.
- [`Papers/arxiv_2405_06488/ModelProblem.lean`](Papers/arxiv_2405_06488/ModelProblem.lean): Continuous boundary value problem, weak formulation on $H_0^1(0, 1)$, closed-form solution $u_\varepsilon$, and singular-perturbation limit $G(x) = x$.
- [`Papers/arxiv_2405_06488/ReLUNetwork.lean`](Papers/arxiv_2405_06488/ReLUNetwork.lean): Partitions $\tau_N$, nodal hat basis $\phi_i$, three-neuron ReLU blocks, `MimicNetParams`, rescaling non-uniqueness, and fixed-hidden-layer characterization.
- [`Papers/arxiv_2405_06488/FiniteElement.lean`](Papers/arxiv_2405_06488/FiniteElement.lean): Conforming linear finite element subspace $V_h \subset H_0^1(0, 1)$, Galerkin solution $u_h$, Céa bound, and tridiagonal stiffness/convection system.
- [`Papers/arxiv_2405_06488/SUPG.lean`](Papers/arxiv_2405_06488/SUPG.lean): Brooks–Hughes SUPG variational problem, upwind tridiagonal system, uniform-partition equivalence, and non-uniform load discrepancy.
- [`Papers/arxiv_2405_06488/CostAnalysis.lean`](Papers/arxiv_2405_06488/CostAnalysis.lean): Exact network realization (Proposition 1), literal and repaired discrete cost functionals, global optimality, and $L^2$ weight regularization.
- [`Papers/arxiv_2405_06488/LearningAnalysis.lean`](Papers/arxiv_2405_06488/LearningAnalysis.lean): Nodal blindness and off-node oscillations in free-hidden networks, unique recovery under fixed hidden-layer parameters, inviscid-limit cost $\mathrm{Cost}(G) = 1$, and joint intended-domain non-vacuity.
- `## Formalization Notes`: Statement discrepancies and formalization notes for `arXiv:2405.06488v2`.
