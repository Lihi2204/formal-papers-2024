# The Price of Cognition and Replicator Equations in Parallel Neural Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Armen Bagdasaryan, Antonios Kalampakas, and Mansoor Saburov,
*The Price of Cognition and Replicator Equations in Parallel Neural Networks*
(`arXiv:2406.06726v1`).

## Source & Attribution

- **Title**: *The Price of Cognition and Replicator Equations in Parallel Neural Networks*
- **Author(s)**: Armen Bagdasaryan, Antonios Kalampakas, Mansoor Saburov
- **Copyright**: Copyright © 2024 Armen Bagdasaryan, Antonios Kalampakas, Mansoor Saburov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.06726 (`arXiv:2406.06726v1`); arXiv q-bio.NC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, and theorems in `main.tex`
(`arXiv:2406.06726v1`) are formalized in `Papers/arxiv_2406_06726/` inside
`namespace Papers.arxiv_2406_06726` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2406_06726.lean`](Papers/arxiv_2406_06726/): Root umbrella re-exporting all modules of the formalization.
- [`Papers/arxiv_2406_06726/Defs.lean`](Papers/arxiv_2406_06726/Defs.lean): Standard simplex $\mathbb{S}^{m-1}$ (`Convexity.StdSimplex`), relative interior $\mathrm{int}\mathbb{S}^{m-1}$, link supports, face distributions $\mathbf{p}_\alpha$, synaptic damage functions, cumulative damage $\mathbf{CD}$, neuropeptide equilibrium, synapses optimum, scaled and polynomial network families, the discrete-time replicator map $\mathcal{R}$, maximum marginal damage $\mu$, Nash equilibria, Lyapunov functions, and stability notions.
- [`Papers/arxiv_2406_06726/PriceOfCognition.lean`](Papers/arxiv_2406_06726/PriceOfCognition.lean): Existence and uniqueness of the neuropeptide equilibrium $\mathbf{x}^{(\mathbf{ne})}$ and synapses optimum $\mathbf{x}^{(\mathbf{so})}$ in $\mathrm{int}\mathbb{S}^{m-1}$, lower bound $\mathbf{PoC}(\mathbf{L}_m) \ge 1$, equality characterization $\mathbf{PoC}(\mathbf{L}_m) = 1 \iff \mathbf{x}^{(\mathbf{ne})} = \mathbf{x}^{(\mathbf{so})}$, and unit price of cognition for scaled homogeneous and heterogeneous polynomial parallel networks (Section 2).
- [`Papers/arxiv_2406_06726/LyapunovStability.lean`](Papers/arxiv_2406_06726/LyapunovStability.lean): Mean-value bounds via $\mu$, simplex and face invariance, ratio-order preservation, decreasing Lyapunov functions $\mathcal{M}_{\mathbf{p}:k}$ and $\mathcal{M}_{\mathbf{p}_\alpha:k}$ (Proposition 1), orbit convergence to face equilibria $\mathbf{p}_{\mathrm{supp}(\mathbf{x})}$ (Proposition 2), and $\ell^1$ ratio-spread bounds (Proposition 3).
- [`Papers/arxiv_2406_06726/MainTheorem.lean`](Papers/arxiv_2406_06726/MainTheorem.lean): Full characterization of fixed points, unique Nash equilibrium $\mathbf{p}$, unique stable (and asymptotically stable) fixed point $\mathbf{p}$, and interior orbit convergence (Theorem A), together with a concrete nonlinear quadratic network instantiation.

## Formalization Notes

- **Generalization of the step-size hypothesis (`-1 < ε` omitted)**: In Theorem A and Propositions 1 and 2, the source paper states the step-size condition as $\varepsilon \in (-1/\mu, 0) \cap (-1, 0)$ (carrying over $\varepsilon \in (-1, 0)$ from equation (1)). In the formalization (`theorem_A_dynamics_of_wof`, `lyapunovRatioDiff_isDecreasingLyapunovFnOn`, `faceLyapunovRatioDiff_isDecreasingLyapunovFnOn`, `replicatorOrbit_tendsto_faceDistribution`, and `replicatorOrbit_tendsto_simplexInterior`), only the bound $-1/\mu < \varepsilon < 0$ is assumed, which strictly generalizes the source statements since $-1 < \varepsilon$ is not needed in the proofs. Likewise, the regularity hypotheses on $\ell$ are restricted to $[0, \bar{p}]$ where $\bar{p} = (\min_i p_i)^{-1}$.
- **Ratio-equality case split in the proof of Proposition 1 (Subsection 3.1)**: In the proof of Proposition 1, the source text states the case split for indices $k, t \in \mathbf{I}_m$ as $x_t = x_k$ versus $x_t \neq x_k$ before forming the difference quotient divided by $x_t/p_t - x_k/p_k$. The exact non-degeneracy condition for that identity is the ratio comparison $x_t/p_t = x_k/p_k$ versus $x_t/p_t \neq x_k/p_k$ (which coincides with $x_t = x_k$ when $\mathbf{p}$ is uniform). The formalization (`ratio_sub_replicatorStep_eq`) uses the exact ratio condition `x t / p t ≠ x k / p k`; the statement of Proposition 1 is unaffected.
- **Weighted reconstruction identity in the proof of Proposition 2 (Subsection 3.2)**: In the proof of Proposition 2, the intermediate display formulas reconstructing $(\mathcal{R}^{(n)}(\mathbf{x}))_{t_0}$ and $(\mathcal{R}^{(n)}(\mathbf{x}))_k$ from $\mathcal{M}_{\mathbf{p}:k}(\mathcal{R}^{(n)}(\mathbf{x}))$ omit the reference weights $p_{t_0}, p_k$ (writing the uniform-weight form $y_{t_0} = \frac{1}{m}(1 + \sum_{k=1}^m \mathcal{M}_{\mathbf{p}:k}(\mathbf{y}))$). For a general positive distribution $\mathbf{p} \in \mathrm{int}\mathbb{S}^{m-1}$, weighting $\mathcal{M}_{\mathbf{p}:k}(\mathbf{y}) = y_{t_0}/p_{t_0} - y_k/p_k$ by $p_k$ and summing gives the exact identity $y_{t_0} = p_{t_0}\bigl(1 + \sum_{k=1}^m p_k \mathcal{M}_{\mathbf{p}:k}(\mathbf{y})\bigr)$ (and its face analogue proved in `face_ratio_reconstruction`). The statement of Proposition 2 is unaffected.
