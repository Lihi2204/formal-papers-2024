# Recursive Material Interpolation for Topology Optimization (`arXiv:2404.18625v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical interpolation framework, sensitivity analysis, and hybrid-excited rotor optimization formulation in Théodore Cherrière's paper *Towards topology optimization of a hybrid-excited machine using recursive material interpolation* (`arXiv:2404.18625v1`, compiled source `Cherriere_SCEE24.tex`).

## Formalization Notes

The notes below record statement discrepancies and specification ambiguities identified while formalizing Théodore Cherrière, *Towards topology optimization of a hybrid-excited machine using recursive material interpolation* (`arXiv:2404.18625v1`, compiled source `Cherriere_SCEE24.tex`).

### 1. Index typo in Algorithm 1 (`Cherriere_SCEE24.tex`, line 181)

- **Source statement**: Line 2 of Algorithm 1 (`drho_k(l, k)`, `Cherriere_SCEE24.tex`, line 181) prints the partial-derivative assignment at node $l$ as
  $$\partial_{\rho_l} \tilde{\kappa} \leftarrow k \sum_{i \in \mathcal{C}(l)} \tilde{\kappa}_l(a, \rho) \frac{\mathrm{d}\omega_i}{\mathrm{d}\rho_l},$$
  using the parent-node interpolation $\tilde{\kappa}_l(a, \rho)$ inside the sum over children $i \in \mathcal{C}(l)$ rather than the child-node interpolation $\tilde{\kappa}_i(a, \rho)$.
- **Why the printed expression degenerates**: Because $\tilde{\kappa}_l(a, \rho)$ does not depend on the child index $i$, it factors out of the sum over $i \in \mathcal{C}(l)$. Since the generalized barycentric shape functions at node $l$ partition unity ($\sum_{i \in \mathcal{C}(l)} \omega_i(\rho_l) = 1$ on a neighborhood of $\rho_l$), differentiating gives $\sum_{i \in \mathcal{C}(l)} \mathrm{d}\omega_i / \mathrm{d}\rho_l = 0$, so the printed assignment evaluates identically to $0$ (`Papers.arxiv_2404_18625.printedAlgo1NodeStep_eq_zero`).
- **Counterexample (`Papers.arxiv_2404_18625.erratum1_printedAlgo1Step_counterexample`)**: On the two-leaf Neveu tree $\mathcal{T} = \{[], [1], [2]\}$ with affine shape functions $\omega_{[1]}(x) = 1 - x$ and $\omega_{[2]}(x) = x$, scalar material values $\kappa_{[1]} = 1$ and $\kappa_{[2]} = 0$, and $x = 1/2$, we have $\tilde{\kappa}_{[]}(x) = 1 - x$, so the true derivative with respect to $\rho_{[]}$ is $-1 \ne 0$, whereas `printedAlgo1NodeStep` returns $0$.
- **Amended formulation (`Papers.arxiv_2404_18625.drhoK`)**: Replacing $\tilde{\kappa}_l(a, \rho)$ by $\tilde{\kappa}_i(a, \rho)$ in line 181 yields
  $$\partial_{\rho_l} \tilde{\kappa} \leftarrow k \sum_{i \in \mathcal{C}(l)} \tilde{\kappa}_i(a, \rho) \frac{\mathrm{d}\omega_i}{\mathrm{d}\rho_l},$$
  which is formalized as `Papers.arxiv_2404_18625.drhoK` and proved to equal the exact single-node and joint Fréchet derivatives of $\tilde{\kappa}_l(a, \rho)$ (`hasFDerivAt_recursiveInterp_node` and `hasFDerivAt_recursiveInterp_joint`).

### 2. Sign typo in Eq. (4) (`Cherriere_SCEE24.tex`, line 199 vs. lines 221–224 and Figure 4)

- **Source statement**: Eq. (4) (`Cherriere_SCEE24.tex`, line 199) prints the multi-regime flux minimization objective as
  $$J_\gamma^{\mathrm{print}}(\phi^+, \phi^-) = -\left(\frac{\gamma + 1}{2}\phi^+ - \frac{\gamma - 1}{2}\phi^-\right),$$
  formalized verbatim as `Papers.arxiv_2404_18625.printedHybridFluxObjective`.
- **Discrepancy with Section 3.2 and Figure 4**: Expanding the printed expression gives $-\frac{1 + \gamma}{2}\phi^+ - \frac{1 - \gamma}{2}\phi^-$, so minimizing $J_{-1}^{\mathrm{print}} = -\phi^-$ maximizes outward flux $\phi^-$ (preferring $(23.1, 23.1)$ over $(-23.1, -23.1)$) and minimizing $J_0^{\mathrm{print}} = -(\phi^+ + \phi^-)/2$ maximizes $\phi^+ + \phi^-$ (preferring $(23.1, 23.1)$ over $(7.3, -7.3)$). By contrast, Section 3.2 (lines 221–224) and Figure 4 state that $\gamma = -1$ maximizes inward flux ($-\phi^-$, yielding $\phi^+ = \phi^- = -23.1\text{ mWb/m}$) and $\gamma = 0$ maximizes outward flux under positive current and inward flux under negative current ($\phi^+ - \phi^-$, yielding $\phi^+ = 7.3, \phi^- = -7.3\text{ mWb/m}$). This separation is proved on the Figure 4 values in `Papers.arxiv_2404_18625.erratum2_printedHybridFluxObjective_discrepancy`.
- **Amended formulation (`Papers.arxiv_2404_18625.hybridFluxObjective`)**: Changing the inner minus sign to plus gives
  $$J_\gamma(\phi^+, \phi^-) = -\left(\frac{\gamma + 1}{2}\phi^+ + \frac{\gamma - 1}{2}\phi^-\right) = -\left(\frac{1 + \gamma}{2}\phi^+ + \frac{1 - \gamma}{2}(-\phi^-)\right),$$
  reconciling Eq. (4) with all three integer regimes in Section 3.2 and Figure 4 (`hybridFluxObjective_one`, `hybridFluxObjective_neg_one`, `hybridFluxObjective_zero`).

### 3. Prose-only specification of the hybridization indicator $sd_0$ (`Cherriere_SCEE24.tex`, lines 243–244)

- **Source statement**: Section 3.2 (lines 243–244) describes $sd_0$ only in prose as "the normalized signed distance to points where $|\phi^+| = |\phi^-|$. It is maximum when $|\phi^+|$ is maximum and $|\phi^-| = 0$, or vice versa" (with Figure 5 provided only as an external graphic).
- **Formalization choice (`Papers.arxiv_2404_18625.hybridizationIndicator`)**: The Euclidean distance from $(\phi^+, \phi^-)$ to the locus $\{|\phi^+| = |\phi^-|\}$ is $\min(|\phi^+ - \phi^-|, |\phi^+ + \phi^-|)/\sqrt{2} = ||\phi^+| - |\phi^-||/\sqrt{2}$ (`min_abs_sub_abs_add_eq_abs_abs_sub`), attaining $\Phi_{\max}/\sqrt{2}$ at the four ideal hybrid points $(\pm\Phi_{\max}, 0)$ and $(0, \pm\Phi_{\max})$. Normalizing by $\Phi_{\max}/\sqrt{2}$ yields $sd_0 = ||\phi^+| - |\phi^-|| / \Phi_{\max}$, which matches the numerical values reported in Figure 6 ($|{-0.3} - {-6.5}|/23.1 \approx 26\%$, $|{-0.6} - {-8.1}|/23.1 \approx 32\%$, $|12.1 - 0.4|/23.1 \approx 50\%$) directly. Because each of the four connected components of $\mathbb{R}^2 \setminus \{|\phi^+| = |\phi^-|\}$ contains one of the four ideal hybrid maxima, `hybridizationIndicator_unique_of_continuous` proves that $||\phi^+| - |\phi^-|| / \Phi_{\max}$ is the unique continuous function with that normalized distance magnitude attaining $+1$ at all four ideal hybrid points.

## Source & Attribution

- **Title**: *Towards topology optimization of a hybrid-excited machine using recursive material interpolation*
- **Author(s)**: Théodore Cherrière
- **Copyright**: Copyright © 2024 Théodore Cherrière (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.18625 (`arXiv:2404.18625v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems in `Papers.arxiv_2404_18625` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Scope formalized**:
  1. **Neveu rooted trees and disassociated product domains** (`Papers.arxiv_2404_18625.NeveuTree`): finite prefix-closed Neveu trees `IsNeveuTree` on `List ℕ+`, child/leaf/internal-node decompositions, well-founded tree induction, canonical Ulam–Harris subtree embeddings (`ulamHarrisListEquiv`), and nodewise splitting of Hilbert metric projection (`metricProj_neveuDomain`), projected negative gradient (`projectedGradient_neveuDomain`), and four-way first-order stationarity (`neveuDomain_criticality_tfae`) on product domains $\mathcal{D}_{\mathcal{T}} = \prod_{l} \mathcal{D}_l$ (Eq. (1)).
  2. **Single-polytope and tree-recursive material interpolation** (`Papers.arxiv_2404_18625.RecursiveInterp`): single-polytope barycentric interpolation `singlePolytopeInterp` (Eq. (2)) including Wachspress coordinates on strictly positively convex planar polygons (`wachspressPolytopeInterp`, built on `PaperLib.Geometry.Wachspress.Basic`) and diagonal non-affinity of bilinear hypercubic interpolation on $[0,1]^2$ (`hypercubeBilinearInterp_nonaffine_diagonal`); tree-recursive interpolation `recursiveInterp` (Eq. (3)) with path-product leaf expansion, partition of unity, convex-hull containment, pure-material vertex path recovery, state Fréchet derivative `hasFDerivAt_recursiveInterp_state`, repaired top-down sensitivity evaluator `drhoK` (Algorithm 1), single-node and joint `PiLp 2` Fréchet derivatives, and chain-rule objective sensitivity `hasFDerivAt_stateObjective_recursiveInterp`.
  3. **Algorithm 1 discrepancy analysis and concrete tree witnesses** (`Papers.arxiv_2404_18625.AlgoSensitivity`): formalization of the printed Algorithm 1 line 181 node step `printedAlgo1NodeStep`, proof that it vanishes identically whenever child shape functions partition unity locally (`printedAlgo1NodeStep_eq_zero`), a concrete depth-1 separation counterexample (`erratum1_printedAlgo1Step_counterexample`), and a depth-2 hierarchical interpolation witness (`depthTwoTree_witness`).
  4. **Hybrid-excited rotor formulation and 16-material domains** (`Papers.arxiv_2404_18625.HybridRotor`): sign-repaired multi-regime flux minimization objective $J_\gamma$ (`hybridFluxObjective`) and printed Eq. (4) comparison (`printedHybridFluxObjective`, `erratum2_printedHybridFluxObjective_discrepancy`), regime specializations ($\gamma = \pm 1, 0$), continuous normalized hybridization indicator $sd_0$ (`hybridizationIndicator`, `hybridizationIndicator_eq_one_iff`, `hybridizationIndicator_unique_of_continuous`), the 16-material rotor catalog (`RotorMaterial`), the 2D regular hexadecagon Wachspress domain (`hexadecagonPolygon`, `hexadecagonInterp`), and the 6D hierarchical Neveu tree domain (`rotorRecursiveTree`).
- **Outside scope (numerical finite-element simulations)**: the 9,663-element 2D nonlinear magnetostatic finite-element solver runs on the BMWi3 rotor geometry and empirical Pareto-front plots in Section 3.2 (Figures 4–6) are numerical engineering experiments rather than mathematical theorems and are not formalized.

## Module Map

- `Papers/arxiv_2404_18625/NeveuTree.lean` — Neveu rooted trees, Ulam–Harris subtree bridge, and nodewise projected-gradient criticality on product domains.
- `Papers/arxiv_2404_18625/RecursiveInterp.lean` — Single-polytope (Eq. (2)) and tree-recursive (Eq. (3)) material interpolation, Wachspress specialization, hypercubic diagonal non-affinity, state derivative, and repaired Algorithm 1 sensitivity `drhoK`.
- `Papers/arxiv_2404_18625/AlgoSensitivity.lean` — Algorithm 1 line 181 discrepancy proof, depth-1 counterexample, and depth-2 hierarchical witness.
- `Papers/arxiv_2404_18625/HybridRotor.lean` — Hybrid-excited flux objective $J_\gamma$ (Eq. (4)) and printed-sign discrepancy, hybridization indicator $sd_0$, 16-material rotor catalog, 2D hexadecagon domain, and 6D recursive tree domain.
- `## Formalization Notes` — Formalization notes on Algorithm 1 (line 181), Eq. (4) (line 199 vs. lines 221–224 and Figure 4), and $sd_0$ (lines 243–244).
