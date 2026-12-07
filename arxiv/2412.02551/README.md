# Quasi-Optimal Interpolation of Gradients and Vector-Fields on Protected Delaunay Meshes in $\mathbb{R}^d$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David M. Williams and Mathijs Wintraecken, *Quasi-Optimal Interpolation of Gradients and Vector-Fields on Protected Delaunay Meshes in $\mathbb{R}^d$* (`arXiv:2412.02551v1`).

## Source & Attribution

- **Title**: *Quasi-Optimal Interpolation of Gradients and Vector-Fields on Protected Delaunay Meshes in $\mathbb{R}^d$*
- **Author(s)**: David M. Williams, Mathijs Wintraecken
- **Copyright**: D. M. Williams and M. Wintraecken
- **Source**: https://arxiv.org/abs/2412.02551 (`arXiv:2412.02551v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, theorem, lemma, corollary, and mathematical remark in `lipics-v2021-sample-article.tex` (`arXiv:2412.02551v1`, Sections 2–4 and Appendix A) is formalized in `Papers/arxiv-2412.02551/` inside `namespace Papers.arxiv_2412_02551`.
- All declarations and proofs—including the Boissonnat–Chazal–Yvinec quadratic protection-to-thickness lower bound, Waldron's $C^2$ simplicial linear interpolation error bound, Rajan's Delaunay min-containment and weighted-edge-length optimality, and high-order multivariate simplicial Lagrange unisolvence and Lebesgue constant bounds—are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- `Papers/arxiv-2412.02551.lean`: Top-level umbrella module re-exporting all nine formalization modules.
- `Papers/arxiv-2412.02551/VariationalPreliminaries.lean`: Section 2 Sobolev $H^1(\Omega)$ and $H^1_0(\Omega)$ spaces, strong-to-weak Poisson integration by parts, Dirichlet bilinear form $a_h$, Lax–Milgram unique Galerkin existence, Ritz Lagrangian minimization, two-mesh Galerkin error identity, and $d$-dimensional roughness functional.
- `Papers/arxiv-2412.02551/MeshAndProtectedDelaunay.lean`: Subsection 3.1 $(\varepsilon, \overline{\eta})$-net and conforming pseudo-manifold simplicial mesh geometry, element thickness $\Xi(K)$, sliver-detecting constant $C_1$, max edge-length constant $C_2$, and the quadratic protection-to-thickness lower bound on protected Delaunay meshes.
- `Papers/arxiv-2412.02551/RajanOptimality.lean`: Subsection 3.2 min-containment radius $R_{K,\min}$, piecewise-linear simplicial interpolation, Rajan's weighted edge-length functionals $\Theta$ and $\widehat{\Theta}$, and Rajan's Delaunay min-containment and weighted-edge-length optimality theorems.
- `Papers/arxiv-2412.02551/SizingAndRajan.lean`: Subsection 3.2 and Appendix A.2 $C^2$ sizing function $\mathcal{D}$, Waldron's piecewise-linear interpolation error bound, and sizing constant $C_3$.
- `Papers/arxiv-2412.02551/LagrangeLebesgue.lean`: Subsection 3.3 and Appendix A.3 high-order simplicial Lagrange interpolation ($N_p = \binom{k+d}{d}$), unisolvent reference nodal sets, simplicial Lebesgue constant $\Lambda$, and $L^\infty$ quasi-optimality relative to best piecewise polynomial approximation.
- `Papers/arxiv-2412.02551/RoughnessFunctional.lean`: Subsection 3.3, Section 4, and Appendices A.1–A.2 edge/roughness functional $\Psi_{\mathcal{T}}$, two-sided $L^2$ norm equivalence, and $L^\infty$ upper bounds.
- `Papers/arxiv-2412.02551/MeshWitnesses.lean`: Planar acute-triangle protected-Delaunay benchmark witness in $\mathbb{R}^2$.
- `Papers/arxiv-2412.02551/BipyramidMesh4D.lean`: Concrete $4$-dimensional ($d = 4 > 2$) two-simplex protected-Delaunay bipyramid mesh witness with non-constant $C^2$ sizing function $\mathcal{D}(x) = (1 + \|x\|^2)^{-1/2}$ and degree $k = 2$ ($N_p = 15$) Lagrange nodes.
- `Papers/arxiv-2412.02551/InterpolationEstimates.lean`: Subsection 3.3, Section 4, and Appendix A.3 high-order piecewise polynomial gradient and vector-field interpolation error estimates and joint $4$-dimensional non-vacuity theorems.
