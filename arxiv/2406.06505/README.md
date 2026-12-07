# Formalization of `arXiv:2406.06505`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Remark 2.3 (eq. (2.4), `main.tex`, lines 446–453; referenced in Section 4, eq. (4.2), line 724)**
   - **Original claim**: Given $x \in S_r(\Omega)$ ($r \ge 1$) and $y \in G$ in a connected locally finite weighted graph $(G, \omega, \mu)$,
     $$\omega(x, y) > 0 \implies y \in S_{r-1}(\Omega) \cup S_{r+1}(\Omega).$$
   - **Note**: On general connected locally finite weighted graphs (the standing assumption (2.2)), two distinct vertices in the same combinatorial sphere $S_r(\Omega)$ can be connected by an edge of positive weight $\omega(x, y) > 0$. By the triangle inequality, $\rho(x, \Omega) = r$ and $\rho(x, y) = 1$ only imply $r - 1 \le \rho(y, \Omega) \le r + 1$, so $y$ may also belong to $S_r(\Omega)$.
   - **Counterexample (`Framework.lean`)**: `Papers.arxiv_2406_06505.exists_pos_weight_same_combSphere` adds the edge $(0, 2)$ to `SimpleGraph.natRayGraph` on $\mathbb{N}$ (producing `triRayGraph`, which is infinite, connected, and locally finite) with $\Omega = \{0\}$ and $r = 1$. Then $1, 2 \in S_1(\{0\})$ and $\omega(1, 2) = 1 > 0$, yet $2 \notin S_0(\{0\}) \cup S_2(\{0\})$.
   - **Adjusted formulation (`Framework.lean`)**: `Papers.arxiv_2406_06505.mem_combSphere_of_pos_weight` proves the sharp inclusion $y \in S_{r-1}(\Omega) \cup S_r(\Omega) \cup S_{r+1}(\Omega)$. Moreover, Section 4 Lemma 4.1 (eq. (4.1)) (`weightedGraphLaplacian_of_isSphericallySymmetric`) holds without requiring $\omega|_{S_r(\Omega) \times S_r(\Omega)} = 0$, because any spherically symmetric function satisfies $f(y) - f(x) = 0$ for all $y \in S_r(\Omega)$.

2. **Finite metric-ball hypothesis in Proposition 3.2, Corollary 3.4, and Proposition 4.3 (`main.tex`, lines 365–372, 513–527, 559–562, 753–771)**
   - **Original claim**: Proposition 3.2, Corollary 3.4, and Proposition 4.3 are stated for an infinite connected locally finite weighted graph equipped with an arbitrary distance function $d$ such that $d(x, x_0) \to \infty$, without assuming that metric balls $B_R(x_0)$ are finite (the corresponding line in Section 2.1, line 370, is commented out in the compiled TeX).
   - **Note**: In the proofs of Proposition 3.2 (line 840) and Proposition 4.3, the Weak Maximum Principle (Lemma 4.2, which requires a finite domain) is applied on metric balls $B_{R_n}(x_0)$. For a general unbounded metric $d$, a metric ball $B_R(x_0)$ can contain infinitely many vertices even when $\sup_x d(x, x_0) = \infty$, causing all three conclusions to fail.
   - **Counterexamples (`PhragmenLindelof.lean`, `Nonuniqueness.lean`)**:
     - `Papers.arxiv_2406_06505.exists_not_phragmen_lindelof_general_without_finite_balls` constructs an unbounded `MetricSpace` on $\mathbb{Z}$ with nearest-neighbor unit weights, $\mu \equiv 1$, $V \equiv 1/2$, barrier $Z(m) = \min(-m/2, 0)$, and global solution $u(m) = 2^{-m}$ satisfying $u(m) / Z(m) \to 0$ as $d(m, 0) \to \infty$, yet $u(0) = 1 > 0$ and $u \neq 0$ (disproving both Proposition 3.2 and Corollary 3.4 without ball finiteness).
     - `Papers.arxiv_2406_06505.exists_not_bounded_sol_tendsto_without_finite_balls` constructs an unbounded `MetricSpace` on $\mathbb{N}$ with nearest-neighbor unit weights, $\mu \equiv 1$, $V(n) = 2^{-n}$, and positive exterior supersolution $h$ on $B_1(0)^c$ with $h(n) \to 0$ as $d(n, 0) \to \infty$, yet every bounded global solution of $\Delta u - V u = 0$ is identically $0$ (disproving Proposition 4.3 without ball finiteness).
   - **Amended theorems (`PhragmenLindelof.lean`, `Nonuniqueness.lean`)**: `phragmen_lindelof_general`, `uniqueness_general`, `exists_bounded_sol_tendsto_of_supersol`, and `infinite_bounded_sol_of_supersol` include the explicit hypothesis `∀ R : ℝ, (Metric.ball x₀ R).Finite`, and `phragmen_lindelof_general_combDist`, `exists_bounded_sol_tendsto_combDist`, and `infinite_bounded_sol_of_supersol_combDist` establish the unconditional versions for the combinatorial distance $\rho$, whose balls are automatically finite (`finite_combDist_le`).

3. **Dimension and base-set scope in Section 3.3 Remark 3.9 (`main.tex`, lines 661–663)**
   - **Original claim**: Remark 3.9 states without dimension or base-set qualification that $(\mathbb{Z}^n, \omega, \mu)$ equipped with the combinatorial metric is not weakly spherically symmetric.
   - **Note**: For $n = 1$ and $\Omega = \{0\}$, $(\mathbb{Z}^1, \omega, \mu)$ *is* weakly spherically symmetric (`Papers.arxiv_2406_06505.isWeaklySymmetric_lattice_one_singleton_zero`), because both vertices $\pm r \in S_r(\{0\})$ ($r \ge 1$) have $\mathfrak{D}_+(\pm r) = \mathfrak{D}_-(\pm r) = 1/2$. Weak spherical symmetry fails for every $n \ge 2$ when $\Omega = \{0\}$ (`Papers.arxiv_2406_06505.not_isWeaklySymmetric_lattice`) and also for $n = 1$ when $\Omega = \{0, 2\}$ (`Papers.arxiv_2406_06505.not_isWeaklySymmetric_lattice_one_pair`).

## Source & Attribution

- **Title**: *Phragmèn-Lindelöf type theorems for elliptic equations on infinite graphs*
- **Author(s)**: Stefano Biagi, Fabio Punzo
- **Copyright**: Copyright © 2024 Stefano Biagi, Fabio Punzo (arXiv preprint; published version © 2025, retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.06505 (`arXiv:2406.06505v2`, 2024); subsequently published in *Potential Analysis* (2025), DOI: https://doi.org/10.1007/s11118-025-10259-4. This formalization is based on the 2024 arXiv preprint (`arXiv:2406.06505v2`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

All compiled definitions, constructions, intermediate lemmas, propositions, theorems, corollaries, remarks, and proofs from `main.tex` (`arXiv:2406.06505v2`) are formalized in Lean 4 inside `namespace Papers.arxiv_2406_06505` on canonical `Mathlib` and `PaperLib` carriers, with every theorem proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Three statement clarifications and discrepancies in `main.tex` (Remark 2.3 / (2.4), the finite metric-ball requirement in Proposition 3.2 / Corollary 3.4 / Proposition 4.3, and the $n = 1$ case of Remark 3.9) are documented in `## Formalization Notes` together with compiling counterexamples and sharp amended theorems.

## Module Map

| File | Mathematical Contents |
|:--- |:--- |
| [`Papers/arxiv_2406_06505.lean`](Papers/arxiv_2406_06505/) | Public umbrella re-exporting all five submodules |
| [`Framework.lean`](Papers/arxiv_2406_06505/Framework.lean) | Weighted graph framework, combinatorial spheres, outer/inner degrees, radial Laplacian, PDE solutions, Weak Maximum Principle, Remark 2.3 counterexample/repair |
| [`Nonuniqueness.lean`](Papers/arxiv_2406_06505/Nonuniqueness.lean) | Finite-domain Dirichlet existence and antitonicity; general exterior-supersolution non-uniqueness criterion (Proposition 4.3) and finite-ball necessity counterexample |
| [`PhragmenLindelof.lean`](Papers/arxiv_2406_06505/PhragmenLindelof.lean) | Shifted barrier (Lemma 5.1), general Phragmèn–Lindelöf principle (Proposition 3.2), bounded-outer-degree Phragmèn–Lindelöf theorem (Theorem 3.3), uniqueness corollaries (Corollaries 3.4 and 3.5), finite-ball necessity counterexample |
| [`SymmetricTrees.lean`](Papers/arxiv_2406_06505/SymmetricTrees.lean) | Spherically symmetric trees and canonical realization via `SimpleGraph.sphericallySymmetricTree`, exponent optimality (Corollary 3.6), outer-degree optimality (Theorem 3.7), comparison dichotomy (Remark 3.8) |
| [`IntLattice.lean`](Papers/arxiv_2406_06505/IntLattice.lean) | Integer lattice `SimpleGraph.intLatticeGraph` with Euclidean norm `latticeNorm`, weak-symmetry analysis (`n = 1` and `n ≥ 2`), Taylor barrier lemmas (Lemmas 6.1–6.3), lattice Phragmèn–Lindelöf (Theorem 3.10), uniqueness (Corollary 3.11), non-uniqueness (Theorem 3.12) |

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 2.1 ((2.1), Definition 2.1, (2.2), `deg`, `Deg`) | `WeightedGraph.IsGraphWeight`, `WeightedGraph.supportGraph`, `WeightedGraph.weightedDegree`, `weightedDegreeNorm`, `locallyFiniteSupportGraph` |
| Section 2.2 (Definition 2.2, (2.3)) | `weightedGraphLaplacian` |
| Section 2.3 ($\rho$, $S_r$, $\mathfrak{D}_\pm$, weak symmetry) | `combDist`, `distToSet`, `combSphere`, `outerDegree`, `innerDegree`, `IsSphericallySymmetric`, `radialVal`, `IsWeaklySymmetric` |
| Section 2.3 Remark 2.3 ((2.4)) | `mem_combSphere_of_pos_weight` (adjusted formulation), `exists_pos_weight_same_combSphere` (counterexample) |
| Section 3 Definition 3.1 ((3.1), (3.2)) | `IsSubsol`, `IsSupersol`, `IsSol`, `IsDirichletSubsol`, `IsDirichletSupersol`, `IsDirichletSol` |
| Section 3.1 Proposition 3.2 & Section 5 | `phragmen_lindelof_general`, `phragmen_lindelof_general_combDist`, `exists_not_phragmen_lindelof_general_without_finite_balls` |
| Section 3.1 Theorem 3.3 ((3.6)–(3.9)) & Section 5 | `tildeZRadial`, `phragmen_lindelof_outerDegree` |
| Section 3.1 Corollary 3.4 & Corollary 3.5 | `uniqueness_general`, `uniqueness_outerDegree` |
| Section 3.2 Spherically symmetric trees (lines 579–596) | `IsSphericallySymmetricTree`, `symmTreeWeight`, `isSphericallySymmetricTree_symmTreeWeight`, `weightedGraphLaplacian_of_isSphericallySymmetricTree` |
| Section 3.2 Corollary 3.6 ((3.10)) | `optimality_alpha_sphericallySymmetricTree` |
| Section 3.2 Theorem 3.7 & Section 5 | `optimality_outerDegree_sphericallySymmetricTree` |
| Section 3.2 Remark 3.8 | `comparison_sphericallySymmetricTree` |
| Section 3.3 Integer lattice `ℤⁿ` (lines 648–659) | `latticeWeight`, `latticeMeasure`, `latticeToEuclidean`, `latticeEuclideanMetric`, `latticeNorm`, `weightedGraphLaplacian_lattice` |
| Section 3.3 Remark 3.9 (line 661) | `not_isWeaklySymmetric_lattice`, `isWeaklySymmetric_lattice_one_singleton_zero`, `not_isWeaklySymmetric_lattice_one_pair` |
| Section 3.3 Theorem 3.10 ((3.11), (3.12)) & Section 6 | `latticeZRadial`, `phragmen_lindelof_lattice` |
| Section 3.3 Corollary 3.11 | `uniqueness_lattice` |
| Section 3.3 Theorem 3.12 ((3.13)) & Section 6 | `optimality_lattice` |
| Section 4 Lemma 4.1 ((4.1)) | `weightedGraphLaplacian_of_isSphericallySymmetric` |
| Section 4 Lemma 4.2 ((4.3)) | `weak_maximum_principle`, `weak_maximum_principle_le` |
| Section 4 Proposition 4.3 | `exists_dirichletSol_const_boundary`, `dirichletSol_const_boundary_anti`, `exists_bounded_sol_tendsto_of_supersol`, `exists_bounded_sol_tendsto_combDist`, `infinite_bounded_sol_of_supersol`, `exists_not_bounded_sol_tendsto_without_finite_balls` |
| Section 5 Lemma 5.1 ((5.1)–(5.5)) | `shiftedBarrier`, `shiftedBarrier_le_neg_one`, `shiftedBarrier_isSubsol` |
| Section 6 Lemma 6.1 | `lattice_power_subsol` |
| Section 6 Lemma 6.2 | `lattice_log_subsol` |
| Section 6 Lemma 6.3 | `lattice_inv_power_supersol` |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2406_06505
lake exe axioms --module Papers.arxiv_2406_06505
```
