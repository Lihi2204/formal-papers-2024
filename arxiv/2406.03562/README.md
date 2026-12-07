# Neural Empirical Interpolation Method for Nonlinear Model Reduction

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, greedy training theory, DeepONet structural
realization, and generalization error analysis of `arXiv:2406.03562`.

## Formalization Notes

Paper: Max Hirsch, Federico Pichi, and Jan S. Hesthaven, *"Neural Empirical Interpolation Method
for Nonlinear Model Reduction"*, `arXiv:2406.03562` (DOI: `10.1137/24m1681434`).

None.

## Source & Attribution

- **Title**: *Neural Empirical Interpolation Method for Nonlinear Model Reduction*
- **Author(s)**: Max Hirsch, Federico Pichi, Jan S. Hesthaven
- **Copyright**: Copyright © 2025 Max Hirsch, Federico Pichi, Jan S. Hesthaven (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.03562 (`arXiv:2406.03562v2`); DOI: https://doi.org/10.1137/24m1681434; SIAM Journal on Scientific Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem in `Papers/arxiv_2406_03562/` is proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms or
unproved conjecture hypotheses.

- **Formalized mathematical scope**:
  - **Section 2 (Problem Setting, POD, and DEIM)**: full-order parameterized nonlinear discrete
    systems on `EuclideanSpace ℝ (Fin n)`, POD–Galerkin reduced-order systems on
    `EuclideanSpace ℝ (Fin r)`, offline-online affine parameter-decomposition identities, and
    DEIM hyper-reduction (`alg:DEIM`) via `Matrix.deimProj` and `Matrix.deimIndices`, including
    compressed online evaluation at selected spatial rows and well-posedness on linearly
    independent nonlinear snapshots.
  - **Sections 3.1–3.3 (NEIM Initialization, Update Step, Orthogonalization, and Weights)**:
    `k`-mode NEIM expansions (`eq:neim_approx`), pointwise and quadrature-weighted squared error
    functionals (`eq:error_expression`), sequential output-data Gram–Schmidt orthogonalization and
    normalization (`alg:gram_schmidt`), exact orthonormal constant-mode sequence generation
    (`Remark 1`), weighted squared mode-training losses (`eq:network_first_mode`,
    `eq:network_j_mode`), Kronecker, Gaussian, and radial cutoff weights
    (`sec:weights_and_stopping`), weighted least-squares normal equations (`eq:theta_system`),
    first-step and equal-weight sample-mean closed forms (`eq:theta1_optimization`), Remark 3's
    diagonal normal-equation closed form under pointwise mode orthogonality, and greedy parameter
    selection without replacement (`alg:NEIM_initialization`, `alg:NEIM_full`).
  - **Section 3.4 (Error Analysis & Local Error Estimate)**: Proposition 1
    (`prop:error-nonincreasing`, proving monotonicity of the quadrature-weighted squared error
    across iterations and pointwise error decay under Kronecker weights), Remark 4's extension to
    general mode-combination error functionals, Remark 5's frozen-coefficient scalar update and
    closed form, and Section 3.4.1's Bochner $L^2(\mathcal{P})$ local error estimate decomposing
    $\mathcal{E}_{\mathrm{NEIM}}^{(k)}$ into projection, training, $|\mathcal{P}|^{1/2}$
    interpolation, and training-interpolation interaction terms (both on general finite measure
    spaces and specialized to compact measurable parameter domains $\mathcal{P} \subseteq \mathbb{R}^p$),
    together with monotonic decay and full-rank ($k = r$) vanishing of the projection error.
  - **Sections 3.5 & 4.1 (DeepONet Equivalence & Exact Constant-Mode NEIM)**: realization of NEIM
    modes via feedforward `NeuralNetwork.ANN` networks with `ContDiff` regularity of the reduced
    Galerkin residual, exact structural equivalence with stacked vector-valued
    `DeepOperator.DeepONet` architectures (`fig:deeponet-diagram`), snapshot-invariant targets and
    exact zero training loss for constant-output networks on solution-independent nonlinearities,
    and concrete multi-dimensional non-vacuity witnesses.
- **Empirical boundary**: the numerical experiments, Adam training runs, singular-value decay
  curves, and finite-difference / PINN / finite-element benchmark plots and tables in Section 4 are
  empirical computational evaluations rather than mathematical theorems and are outside the scope of
  formal proof.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2406_03562/Defs.lean` | FOM/ROM equations, POD lifting/projection, affine precomputation, DEIM hyper-reduction, and NEIM expansion and error functionals |
| `Papers/arxiv_2406_03562/Orthogonalization.lean` | Output-data Gram–Schmidt sweep (`alg:gram_schmidt`), exact orthonormal constant-mode basis construction, mode-training losses, and weight kernels |
| `Papers/arxiv_2406_03562/GreedyTraining.lean` | Weighted least-squares normal equations (`eq:theta_system`), closed-form special cases, greedy selection without replacement, Proposition 1 (`prop:error-nonincreasing`), and Remarks 3–5 |
| `Papers/arxiv_2406_03562/LocalErrorEstimate.lean` | Bochner $L^2$ local error estimate (three-term, Hölder, four-term, and compact $\mathcal{P} \subseteq \mathbb{R}^p$ forms) and projection-error monotonicity and vanishing |
| `Papers/arxiv_2406_03562/NeuralRealization.lean` | Feedforward `ANN` mode realization, smoothness, stacked `DeepONet` equivalence (`fig:deeponet-diagram`), exact constant-mode zero-loss theorem, and non-degenerate witnesses |
| `Papers/arxiv_2406_03562.lean` | Top-level paper umbrella re-exporting all modules |
