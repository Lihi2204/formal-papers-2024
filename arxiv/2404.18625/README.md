# Recursive Material Interpolation for Topology Optimization (`arXiv:2404.18625`)

Lean 4 formalization of the mathematical interpolation framework, sensitivity analysis, and hybrid-excited rotor optimization formulation in Théodore Cherrière's paper *Towards topology optimization of a hybrid-excited machine using recursive material interpolation* (`arXiv:2404.18625`, compiled source `Cherriere_SCEE24.tex`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Théodore Cherrière, *Towards topology optimization of a hybrid-excited machine using recursive material interpolation* (`arXiv:2404.18625`, compiled source `Cherriere_SCEE24.tex`).

### 1. Index typo in Algorithm 1 (`Cherriere_SCEE24.tex`, line 181)

- **Source statement**: Line 2 of Algorithm 1 (`drho_k(l, k)`, `Cherriere_SCEE24.tex`, line 181) prints the partial-derivative assignment at node $l$ as
  $$\partial_{\rho_l} \tilde{\kappa} \leftarrow k \sum_{i \in \mathcal{C}(l)} \tilde{\kappa}_l(a, \rho) \frac{\mathrm{d}\omega_i}{\mathrm{d}\rho_l},$$
  using the parent-node interpolation $\tilde{\kappa}_l(a, \rho)$ inside the sum over children $i \in \mathcal{C}(l)$ rather than the child-node interpolation $\tilde{\kappa}_i(a, \rho)$.
- **Why the printed expression degenerates**: Because $\tilde{\kappa}_l(a, \rho)$ does not depend on the child index $i$, it factors out of the sum over $i \in \mathcal{C}(l)$. Since the generalized barycentric shape functions at node $l$ partition unity ($\sum_{i \in \mathcal{C}(l)} \omega_i(\rho_l) = 1$ on a neighborhood of $\rho_l$), differentiating gives $\sum_{i \in \mathcal{C}(l)} \mathrm{d}\omega_i / \mathrm{d}\rho_l = 0$, so the printed assignment evaluates identically to $0$ (`Papers.arxiv_2404_18625.printedAlgo1NodeStep_eq_zero`).
- **Counterexample (`Papers.arxiv_2404_18625.erratum1_printedAlgo1Step_counterexample`)**: On the two-leaf Neveu tree $\mathcal{T} = \{[], [1], [2]\}$ with affine shape functions $\omega_{[1]}(x) = 1 - x$ and $\omega_{[2]}(x) = x$, scalar material values $\kappa_{[1]} = 1$ and $\kappa_{[2]} = 0$, and $x = 1/2$, we have $\tilde{\kappa}_{[]}(x) = 1 - x$, so the true derivative with respect to $\rho_{[]}$ is $-1 \ne 0$, whereas `printedAlgo1NodeStep` returns $0$.
- **Amended formulation (`Papers.arxiv_2404_18625.drhoK`)**: Replacing $\tilde{\kappa}_l(a, \rho)$ by $\tilde{\kappa}_i(a, \rho)$ in line 181 yields
  $$\partial_{\rho_l} \tilde{\kappa} \leftarrow k \sum_{i \in \mathcal{C}(l)} \tilde{\kappa}_i(a, \rho) \frac{\mathrm{d}\omega_i}{\mathrm{d}\rho_l},$$
  which is formalized as `Papers.arxiv_2404_18625.drhoK` and proved to equal the exact single-node and joint Fréchet derivatives of $\tilde{\kappa}_l(a, \rho)$ (`hasFDerivAt_recursiveInterp_node` and `hasFDerivAt_recursiveInterp_joint`).

## Source & Attribution

- **Title**: *Towards topology optimization of a hybrid-excited machine using recursive material interpolation*
- **Author(s)**: Théodore Cherrière
- **Copyright**: Copyright © 2024 Théodore Cherrière (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.18625 (`arXiv:2404.18625`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems in `Papers.arxiv_2404_18625` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Scope formalized**:
  1. **Neveu rooted trees and disassociated product domains** (`Papers.arxiv_2404_18625.NeveuTree`): finite prefix-closed Neveu trees `IsNeveuTree` on `List ℕ+`, child/leaf/internal-node decompositions, well-founded tree induction, canonical Ulam–Harris subtree embeddings (`ulamHarrisListEquiv`), and nodewise splitting of Hilbert metric projection (`metricProj_neveuDomain`), projected negative gradient (`projectedGradient_neveuDomain`), and four-way first-order stationarity (`neveuDomain_criticality_tfae`) on product domains $\mathcal{D}_{\mathcal{T}} = \prod_{l} \mathcal{D}_l$ (Eq. (1)).
  2. **Single-polytope and tree-recursive material interpolation** (`Papers.arxiv_2404_18625.RecursiveInterp`): single-polytope barycentric interpolation `singlePolytopeInterp` (Eq. (2)) including Wachspress coordinates on strictly positively convex planar polygons (`wachspressPolytopeInterp`, built on `PaperLib.Geometry.Wachspress.Basic`) and diagonal non-affinity of bilinear hypercubic interpolation on $[0,1]^2$ (`hypercubeBilinearInterp_nonaffine_diagonal`); tree-recursive interpolation `recursiveInterp` (Eq. (3)) with path-product leaf expansion, partition of unity, convex-hull containment, pure-material vertex path recovery, state Fréchet derivative `hasFDerivAt_recursiveInterp_state`, repaired top-down sensitivity evaluator `drhoK` (Algorithm 1), single-node and joint `PiLp 2` Fréchet derivatives, and chain-rule objective sensitivity `hasFDerivAt_stateObjective_recursiveInterp`.
  3. **Algorithm 1 discrepancy analysis and concrete tree witnesses** (`Papers.arxiv_2404_18625.AlgoSensitivity`): formalization of the printed Algorithm 1 line 181 node step `printedAlgo1NodeStep`, proof that it vanishes identically whenever child shape functions partition unity locally (`printedAlgo1NodeStep_eq_zero`), a concrete depth-1 separation counterexample (`erratum1_printedAlgo1Step_counterexample`), and a depth-2 hierarchical interpolation witness (`depthTwoTree_witness`).
  4. **Hybrid-excited rotor formulation and 16-material domains** (`Papers.arxiv_2404_18625.HybridRotor`): multi-regime flux minimization objective $J_\gamma$ (Eq. (4)) and regime specializations ($\gamma = \pm 1, 0$), normalized signed hybridization indicator $sd_0$ (`hybridizationIndicator`) and ideal-hybrid characterization (`hybridizationIndicator_eq_one_iff`), the 16-material rotor catalog (`RotorMaterial`), the 2D regular hexadecagon Wachspress domain (`hexadecagonPolygon`, `hexadecagonInterp`), and the 6D hierarchical Neveu tree domain (`rotorRecursiveTree`).
- **Outside scope (numerical finite-element simulations)**: the 9,663-element 2D nonlinear magnetostatic finite-element solver runs on the BMWi3 rotor geometry and empirical Pareto-front plots in Section 3.2 (Figures 4–6) are numerical engineering experiments rather than mathematical theorems and are not formalized.

## Module Map

- `Papers/arxiv_2404_18625.lean` — Top-level entry point re-exporting all formalization modules.
- `Papers/arxiv_2404_18625/NeveuTree.lean` — Neveu rooted trees, Ulam–Harris subtree bridge, and nodewise projected-gradient criticality on product domains.
- `Papers/arxiv_2404_18625/RecursiveInterp.lean` — Single-polytope (Eq. (2)) and tree-recursive (Eq. (3)) material interpolation, Wachspress specialization, hypercubic diagonal non-affinity, state derivative, and repaired Algorithm 1 sensitivity `drhoK`.
- `Papers/arxiv_2404_18625/AlgoSensitivity.lean` — Algorithm 1 line 181 discrepancy proof, depth-1 counterexample, and depth-2 hierarchical witness.
- `Papers/arxiv_2404_18625/HybridRotor.lean` — Hybrid-excited flux objective $J_\gamma$ (Eq. (4)), hybridization indicator $sd_0$, 16-material rotor catalog, 2D hexadecagon domain, and 6D recursive tree domain.
- `## Formalization Notes` — Formalization note on the Algorithm 1 line 181 statement discrepancy.
