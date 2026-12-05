# Convergent Finite Elements on Arbitrary Meshes, the WG Method (`arXiv:2407.19382`)

Lean 4 formalization of Ran Zhang and Shangyou Zhang, *Convergent finite elements on arbitrary meshes, the WG method* (`arXiv:2407.19382`, `max_angle.tex`).

## Scope

All definitions, lemmas, theorems, counterexamples, and non-vacuity witnesses in this formalization are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Section 2 (Weak Galerkin Formulation & Well-Posedness)**:
  - Defines the global Weak Galerkin finite element space $V_h = \{v_h = \{v_0, v_b\} : v_0|_T \in P_k(T),\ v_b|_e \in P_{k+1}(e),\ v_b|_{\partial\Omega} = 0\}$ (`\eqref{V-h}`), the Riesz-realized discrete weak gradient $\nabla_w v_h|_T \in [P_{k+1}(T)]^d$ (`\eqref{w-g}`), its integration-by-parts characterization (`\eqref{w-g2}`), and the discrete Poisson equation $(\nabla_w u_h, \nabla_w v_h)_0 = (f, v_h)_0$ (`\eqref{finite}`), reusing `HybridHighOrder.PolytopalMesh` and `FiniteElement.brokenInner` / `FiniteElement.brokenNorm`.
  - Proves the reference-simplex subspace disjointness $V_1(\hat T_d) \cap V_2(\hat T_d) = \{0\}$ and strengthened Cauchy–Schwarz bound `(1 - γ) * ‖p‖^2 ≤ ‖p + w‖^2` with $\gamma \in [0, 1)$ (`\eqref{t-0}`), bridged to `HasLocalWeakGradControl` via `hasLocalWeakGradControl_of_subspace_scs` and `refSimplex_hasLocalWeakGradControl`.
  - Proves global weak-gradient control $\|\nabla v_0\|_0 \le (1 - \gamma)^{-1/2} \|\nabla_w v_h\|_0$ (Lemma 2.1) under uniform elementwise control (`HasLocalWeakGradControl`), documents the degenerate-simplex failure of the intermediate affine-scaling bound `\eqref{t-g}` and the condition-number repair in `## Formalization Notes` with a compiling counterexample (`exists_degenerate_simplex_angle_blowup`), and chains Lemma 2.1 directly into kernel injectivity $\nabla_w u_h = 0 \implies u_h = 0$ and unique solvability of the discrete WG linear system (Lemma 2.2).
- **Section 3 (Superconvergent Error Estimates)**:
  - Proves the local $L^2$-projection commuting identity $\nabla_w Q_h u = \Pi_{k+1} \nabla u$ (`\eqref{p-c}`), the Poisson consistency identity (`\eqref{p1}`), and chains them with `IsWGSolution` to prove the Brezzi–Douglas–Marini (BDM) interpolant error equation (`\eqref{p2}`), the two-order superconvergent discrete energy estimate $\|\Pi_{k+1}\nabla u - \nabla_w u_h\|_0 \le C_E h^{k+2}|u|_{k+3}$ (`\eqref{h1e}`), the Aubin–Nitsche $L^2$ duality identity and estimate $\|\Pi_k u - u_0\|_0 \le C_{L^2} h^{k+3}|u|_{k+3}$ (`\eqref{w}`–`\eqref{reg}`), and Theorem 3.1, parameterized explicitly by the BDM interpolant, local Sobolev approximation estimates, and full elliptic regularity `\eqref{reg}`.
- **Section 4 (Analytical Benchmarks & Non-Degenerate WG Realization)**:
  - Proves the exact 2D and 3D manufactured Poisson identities $-\Delta u = f$ and homogeneous Dirichlet boundary conditions for `\eqref{s-1}` and `\eqref{s-2}`, together with a concrete non-degenerate two-cell $P_1(T)$ / $P_2(T)$ Weak Galerkin instantiation (`twoCellP1_hasWeakGradGradientBound`, `twoCellP1_existsUnique_solution`, `twoCellWG_nontrivial_solution_and_convergence`) with nonzero cell gradient, nonzero divergence, nonzero source `f ≠ 0`, and nonzero discrete solution `u_h ≠ 0`. Empirical floating-point error tables (Tables 1–4) from the numerical experiments are not formalized.

## Module Map

- [`Papers/arxiv_2407_19382.lean`](Papers/arxiv_2407_19382/): Root umbrella importing and re-exporting all five submodules.
- [`Papers/arxiv_2407_19382/ReferenceElement.lean`](Papers/arxiv_2407_19382/ReferenceElement.lean): Unit reference simplex $\hat T_d$, polynomial vector space $[P_{k+1}(\hat T_d)]^d$ with genuine Lebesgue $L^2(\hat T_d)$ inner product, subspace disjointness $V_1(\hat T_d) \cap V_2(\hat T_d) = \{0\}$, strengthened Cauchy–Schwarz (`\eqref{t-0}`), affine matrix-scaling condition-number bound, and degenerate-simplex counterexample (`\eqref{t-g}`).
- [`Papers/arxiv_2407_19382/SpaceAndWeakGrad.lean`](Papers/arxiv_2407_19382/SpaceAndWeakGrad.lean): Global WG space `WGSpace` (`\eqref{V-h}`), Riesz-realized discrete weak gradient `localWeakGrad` / `weakGradLM` (`\eqref{w-g}`, `\eqref{w-g2}`), and discrete Poisson equation `IsWGSolution` (`\eqref{finite}`) built on `FiniteElement.brokenInner` and `FiniteElement.brokenNorm`.
- [`Papers/arxiv_2407_19382/WellPosedness.lean`](Papers/arxiv_2407_19382/WellPosedness.lean): Subspace strengthened Cauchy–Schwarz bridge (`hasLocalWeakGradControl_of_subspace_scs`, `refSimplex_hasLocalWeakGradControl`), Lemma 2.1 (`lemma_2_1_grad_bound_of_uniform_local`), boundary trace vanishing, face-adjacency kernel injectivity (`eq_zero_of_weakGrad_eq_zero`), and Lemma 2.2 unique solvability (`lemma_2_2_existsUnique_isWGSolution`, `lemma_2_2_existsUnique_of_uniform_local`).
- [`Papers/arxiv_2407_19382/Convergence.lean`](Papers/arxiv_2407_19382/Convergence.lean): Local $L^2$-projection `wgProj` and commuting identity (`weakGrad_wgProj_eq_projVec_grad`, `\eqref{p-c}`), consistency identity (`consistency_identity`, `\eqref{p1}`), BDM interpolant error equation (`error_equation_bdm`, `\eqref{p2}`), energy supercloseness (`weakGrad_error_bound`, `\eqref{h1e}`), Aubin–Nitsche $L^2$ duality identity and bound (`l2_duality_identity`, `l2_error_bound`), and Theorem 3.1 (`theorem_3_1_convergence`).
- [`Papers/arxiv_2407_19382/ExamplesAndSanity.lean`](Papers/arxiv_2407_19382/ExamplesAndSanity.lean): Exact 2D (`\eqref{s-1}`) and 3D (`\eqref{s-2}`) manufactured Poisson benchmarks and concrete non-degenerate two-cell $P_1(T)$ / $P_2(T)$ WG realization with nonzero `gradOp`, `divOp`, `f`, and `u_h`.
- `## Formalization Notes`: Mathematical note, counterexample, and condition-number repair documentation for the intermediate affine-scaling bound `\eqref{t-g}` in Lemma 2.1.

## Formalization Notes

1. **Section 2, Proof of Lemma 2.1 (`max_angle.tex`, lines 240–268, equations `\eqref{Zhang}`–`\eqref{t-g}`)**:
   In the proof of Lemma 2.1, the paper maps the unit reference simplex $\hat T$ to a general simplex $T = F(\hat T)$ via an affine transformation $F$ with constant Jacobian scaling matrix $M = J(F)^{-T} |J(F)|^{1/2}$, defines $u_0(\hat{\mathbf{x}}) = \hat v_0(M\hat{\mathbf{x}})$ and $u_2(\hat{\mathbf{x}}) = \hat v_2(M\hat{\mathbf{x}})$ in `\eqref{Zhang}`, and concludes in `\eqref{t-g}` that
   $$\|\nabla_w v_h\|_T^2 \ge (1 - \gamma)\|\nabla v_0\|_T^2$$
   with the same mesh-independent constant $\gamma < 1$ from the reference element inequality `\eqref{t-0}`.
   Under the paper's standing assumption of arbitrary simplices without shape-regularity bounds, this intermediate elementwise affine-scaling inequality `\eqref{t-g}` does not hold uniformly as the affine matrix $M$ degenerates:
   - First, applying the chain rule to `\eqref{Zhang}` gives $\hat\nabla u_0(\hat{\mathbf{x}}) = M\hat\nabla\hat v_0(M\hat{\mathbf{x}})$ (evaluated at $M\hat{\mathbf{x}}$ rather than $\hat{\mathbf{x}}$), and the change of variables $\tilde{\mathbf{x}} = M\hat{\mathbf{x}}$ maps $\hat T$ onto $M(\hat T)$ with Jacobian factor $|\det M| = |J(F)|^{(d-2)/2}$ (which differs from $1$ in three dimensions).
   - Second, even for fixed vectors $p, w$ satisfying the reference-element strengthened Cauchy–Schwarz lower bound $\|p + w\|^2 \ge (1 - \gamma)\|p\|^2$, applying an invertible matrix $M$ can shrink $\|M(p + w)\|^2$ relative to $\|Mp\|^2$ proportionally to $\kappa(M)^{-2} = (\|M\|\|M^{-1}\|)^{-2}$.
   - **Formal counterexample**: `Papers.arxiv_2407_19382.exists_degenerate_simplex_angle_blowup` in `Papers/arxiv_2407_19382/ReferenceElement.lean` constructs, for every $\varepsilon \ne 0$, an explicit invertible $3 \times 3$ scaling matrix $M_\varepsilon$ (corresponding to a sliver tetrahedron of thickness $\varepsilon$) and nonzero vectors $p, w \in \mathbb{R}^3$ such that $\|M_\varepsilon p\|^2 = 1$ while $\|M_\varepsilon(p + w)\|^2 = 2\varepsilon^2 \to 0$ as $\varepsilon \to 0$.
   - **Formalization scope and condition-number bound**:
     - `Papers.arxiv_2407_19382.exists_refSimplex_strengthened_cauchy_schwarz` (`ReferenceElement.lean`) and `Papers.arxiv_2407_19382.refSimplex_hasLocalWeakGradControl` (`WellPosedness.lean`) prove the reference-simplex bound `\eqref{t-0}` and local weak-gradient control on $\hat T_d$.
     - `Papers.arxiv_2407_19382.norm_map_sq_le_of_strengthened_cauchy_schwarz` (`ReferenceElement.lean`) proves the sharp condition-number-dependent bound
       $$\|Mp\|^2 \le \frac{\|M\|^2 \|M^{-1}\|^2}{1 - \gamma} \|M(p + w)\|^2,$$
       which yields uniform elementwise control `HasLocalWeakGradControl` on any shape-regular simplex family with bounded condition number $\|M\| \|M^{-1}\| \le \kappa_0$.
     - `Papers.arxiv_2407_19382.lemma_2_1_grad_bound_of_uniform_local` (`WellPosedness.lean`) proves the global estimate $\|\nabla v_0\|_0 \le (1 - \gamma)^{-1/2} \|\nabla_w v_h\|_0$ under the uniform elementwise control `HasLocalWeakGradControl` (which is also verified directly without affine scaling on a non-degenerate $P_1(T)$/$P_2(T)$ mesh in `Papers.arxiv_2407_19382.twoCellP1_hasWeakGradGradientBound`).

## Source & Attribution

- **Title**: *Convergent finite elements on arbitrary meshes, the WG method*
- **Author(s)**: Ran Zhang, Shangyou Zhang
- **Copyright**: Copyright © 2024 Ran Zhang, Shangyou Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.19382 (`arXiv:2407.19382`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
