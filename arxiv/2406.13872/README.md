# Least SQuares Discretizations (LSQD): Lean 4 Formalization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 (`v4.36.0`, `module` system) formalization of the mathematical foundations, discretization operators, linear system assembly, preconditioning, stabilization, and *a posteriori* error estimator of the Least SQuares Discretizations (LSQD) method from:

- **Anna Kucherova, Gbocho M. Terasaki, Selma Strango, Maxime Theillard**, *Least SQuares Discretizations (LSQD): a robust and versatile meshless paradigm for solving elliptic PDEs*, `arXiv:2406.13872` (submitted 2024-06-19).

All Lean definitions and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, and are scoped inside `namespace Papers.arxiv_2406_13872`.

## Formalization Notes

The notes below record three mathematical discrepancies identified in the compiled LaTeX source `Lsqd.tex` (`arXiv:2406.13872`, submitted 2024-06-19) during formalization, together with their compiling Lean counterexamples and amended theorems.

---

### 1. Neighborhood Graph Connectivity vs. Adjacency Matrix Invertibility (Section 2.2.2, Condition (ii))

- **Source location**: `Lsqd.tex`, Section 2.2.2, Condition (ii) ("Connectivity"), line 262.
- **Compiled source statement**:
  > *"**Connectivity -** The neighbors' adjacency matrix must be invertible, or in other words the neighboring graph must be irreducible. In practice, it means that traveling along neighboring connection, you should be able to travel from any point $\mathbf{x}_i$ to any other point $\mathbf{x}_j$."*
- **Note**: Irreducibility (strong connectivity) of a finite directed graph and invertibility of its $\{0, 1\}$-adjacency matrix are logically independent in both directions:
  1. A strongly connected neighborhood graph (even when loopless, symmetric, or containing self-loops) can have a singular adjacency matrix. For example, a 1-node loopless graph $K_1$ has 0-step reflexive reachability between all pairs of vertices yet its $1 \times 1$ zero adjacency matrix is singular, the 3-node complete graph with self-loops has the all-ones adjacency matrix $J_3$ ($\det J_3 = 0$), and the loopless undirected 4-cycle $C_4$ is strongly connected with $\det A(C_4) = 0$.
  2. Conversely, a directed neighborhood graph with an invertible adjacency matrix need not be strongly connected. For example, a 2-node graph consisting of two isolated nodes with self-loops has identity adjacency matrix $I_2 = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$ ($\det = 1$) yet has no directed path between distinct nodes (likewise, adding a single directed edge $0 \to 1$ gives upper-triangular $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ with $\det = 1$ while node $0$ remains unreachable from node $1$).
- **Lean counterexamples and repaired formalization** (`Papers/arxiv_2406_13872/Neighborhoods.lean`):
  - `exists_one_node_loopless_stronglyConnected_not_isUnit_adjMatrix`: explicit 1-node loopless strongly connected graph (`IsStronglyConnectedGraph` via 0-step `Relation.ReflTransGen.refl`) whose $1 \times 1$ zero adjacency matrix is not a unit.
  - `exists_stronglyConnected_not_isUnit_adjMatrix`: explicit 3-node strongly connected neighborhood graph with self-loops whose `{0, 1}`-adjacency matrix is not a unit.
  - `exists_loopless_stronglyConnected_not_isUnit_adjMatrix` (via `c4Adj`, `c4Adj_irrefl`, `isStronglyConnectedGraph_c4Adj`, `not_isUnit_neighborhoodAdjMatrix_c4Adj`): explicit 4-node loopless symmetric strongly connected graph whose adjacency matrix is not a unit.
  - `exists_isUnit_not_stronglyConnected_adjMatrix`: explicit 2-node self-loop graph (`adj i j = decide (i = j)`) whose adjacency matrix is the identity unit `1` yet is not strongly connected.
  - **Formalization**: Formalize graph irreducibility directly as strong connectivity `IsStronglyConnectedGraph` (mutual reachability via `Relation.ReflTransGen`), matching the operational reachability condition described in the second sentence of Condition (ii), without equating it to `IsUnit (neighborhoodAdjMatrix adj)`.

---

### 2. Minimum 2D Neighborhood Cardinality for Polynomial Order $P = 7$ (Section 3.1, Equation (17))

- **Source location**: `Lsqd.tex`, Section 3.1, eq. (17), lines 390–399.
- **Compiled source statement**:
  For a 2D polynomial basis of maximum total degree $P$, the basis cardinality is $Q = \frac{(P + 1)(P + 2)}{2}$ (eq. (16)), and the $d = 2$ system-size inequality $Q \le 4\eta - 3$ (Section 3, eq. (13)) yields
  $$\eta \ge \frac{(P + 1)(P + 2) + 6}{8} \qquad \text{(eq. (17))}.$$
  Line 398 then states:
  > *"Consider, for example, using a polynomial order $P=7$, from the above condition we see that $\eta\geq 9$."*
- **Note**: For $P = 7$, the number of 2D basis functions is $Q = \frac{8 \cdot 9}{2} = 36$, and the right-hand side of eq. (17) evaluates to
  $$\frac{(7 + 1)(7 + 2) + 6}{8} = \frac{72 + 6}{8} = \frac{78}{8} = 9.75.$$
  Because the neighborhood cardinality $\eta \in \mathbb{N}$ is an integer, $\eta \ge 9.75$ requires $\eta \ge 10$ (which yields $4 \cdot 10 - 3 = 37 \ge 36$ interior equations per neighborhood), whereas $\eta = 9$ provides only $4 \cdot 9 - 3 = 33 < 36$ equations (and $8 \cdot 9 = 72 < 78$).
- **Lean counterexamples and amended theorem** (`Papers/arxiv_2406_13872/Neighborhoods.lean`):
  - `quadBasisCount_seven`: proves `quadBasisCount 7 = 36`.
  - `quadBasisCount_seven_not_le_nine`: proves `¬ (quadBasisCount 7 ≤ neighborhoodEqCount 2 9)`.
  - `not_quadBasisCount_seven_ineq_nine`: proves `¬ ((7 + 1) * (7 + 2) + 6 ≤ 8 * 9)`.
  - `quadBasisCount_seven_le_iff` (repaired sharp threshold): proves `quadBasisCount 7 ≤ neighborhoodEqCount 2 η ↔ 10 ≤ η`.

---

### 3. Sign in the Gershgorin Lower Bound for $\lambda_{\min}(A^T A)$ (Section 3.5)

- **Source location**: `Lsqd.tex`, Section 3.5 ("Stabilization of the LSQ System"), lines 465–470.
- **Compiled source statement**:
  When estimating the extremal eigenvalues of $C = A^T A$ via Gershgorin's circle theorem, lines 466–469 state:
  $$\lambda_{\max} = \max_{k=1..M} c_{kk} + \sum_{l \ne k} |c_{kl}|,$$
  $$\lambda_{\min} = \max\left(0, \min_{k=1..M} c_{kk} + \sum_{l \ne k} |c_{kl}|\right),$$
  where $c_{kl}$ are the entries of $A^T A$ (note also that $A^T A$ is $(Q \times N) \times (Q \times N)$, whereas $M$ denotes the row count of $A$).
- **Note**: By Gershgorin's circle theorem for a real symmetric positive semidefinite matrix $C$, each eigenvalue lies in $\bigcup_k [c_{kk} - r_k, c_{kk} + r_k]$ with $r_k = \sum_{l \ne k} |c_{kl}|$. Consequently, the lower endpoint of each Gershgorin interval is $c_{kk} - \sum_{l \ne k} |c_{kl}|$, not $c_{kk} + \sum_{l \ne k} |c_{kl}|$. Whenever $C = A^T A$ has nonzero off-diagonal entries, $\max\bigl(0, \min_k (c_{kk} + \sum_{l \ne k} |c_{kl}|)\bigr)$ can strictly exceed $\lambda_{\min}(A^T A)$. Moreover, substituting an overestimated $\lambda_{\min}$ into the damping formula
  $$\epsilon_{\min} = \frac{\lambda_{\max} - \kappa_{\max} \lambda_{\min}}{\kappa_{\max} - 1}$$
  can underestimate the Tikhonov perturbation $\epsilon$ needed to guarantee $\kappa_2(A^T A + \epsilon I) \le \kappa_{\max}$ (and can even produce negative values when $\kappa_{\max} \lambda_{\min}^{\text{est}} > \lambda_{\max}$).
- **Lean counterexamples and amended theorems** (`Papers/arxiv_2406_13872/Stabilization.lean`):
  - `exists_not_paperGershgorinLowerPlus_le_minEigenvalue`: constructs the overdetermined full-column-rank $3 \times 2$ design matrix
    $$A = \begin{pmatrix} 1 & 1 \\ 1 & 0 \\ 0 & 1 \end{pmatrix}, \qquad A^T A = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix},$$
    for which $A^T A$ is symmetric positive definite with true eigenvalues $\lambda_{\min}(A^T A) = 1$ and $\lambda_{\max}(A^T A) = 3$ and repaired signed Gershgorin lower bound `gershgorinLower (Aᵀ * A) = 1`, whereas `paperGershgorinLowerPlus (Aᵀ * A) = 3 > 1`.
  - `exists_paperGershgorin_insufficient_damping`: for target condition number $\kappa_{\max} = 2$ on the same matrix $A$, clamping the $+$-signed Gershgorin damping estimate at $0$ gives $\epsilon = 0$ and unstabilized condition number $\kappa_2(A^T A) = 3 > 2$, whereas the repaired signed Gershgorin lower bound gives $\epsilon = 1 > 0$ and $\kappa_2(A^T A + 1 \cdot I) = 2 \le 2$.
  - **Formalization**: Define `gershgorinLower C = max 0 (inf'_k (C k k - C.offDiagRowSum k))` and `gershgorinUpper C = sup'_k (C k k + C.offDiagRowSum k)` over the column index type of $A$, prove `gershgorinLower C ≤ λ_min(C)` and `λ_max(C) ≤ gershgorinUpper C`, and prove in `spectralCond_tikhonov_le_of_gershgorin` that for any $1 < \kappa_{\max}$ and any $\epsilon > 0$ satisfying $\epsilon \ge (\mathrm{gershgorinUpper}(A^T A) - \kappa_{\max} \cdot \mathrm{gershgorinLower}(A^T A)) / (\kappa_{\max} - 1)$, the stabilized matrix $A^T A + \epsilon I$ is positive definite with $\kappa_2(A^T A + \epsilon I) \le \kappa_{\max}$.

## Source & Attribution

- **Title**: *Least SQuares Discretizations (LSQD): a robust and versatile meshless paradigm for solving elliptic PDEs*
- **Author(s)**: Anna Kucherova, Gbocho M. Terasaki, Selma Strango, Maxime Theillard
- **Copyright**: Copyright © 2024 Anna Kucherova, Gbocho M. Terasaki, Selma Strango, Maxime Theillard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.13872 (`arXiv:2406.13872v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Coverage

- **Formalized under standard Lean axioms**:
  - Continuous second-order elliptic and Helmholtz differential operators, generalized Robin/Dirichlet/Neumann boundary operators, classical $C^2$ solution predicates, pure Neumann constant-shift kernel invariance, exact 1D Poisson and 2D elliptic/Helmholtz exponential benchmarks, and 2D unit-square and octofoil test domains (`EllipticProblem.lean`).
  - Real convex-hull vicinities, 1D centered rescaled monomial bases, bivariate total-degree exponent counting, and 2D centered rescaled tensor-product bases with exact Fréchet derivatives, gradients, Laplacians, linear independence, and polynomial reproduction (`LocalBasis.lean`).
  - $d$-dimensional neighborhood equation counting, overdetermined system-size inequalities, directed neighborhood graph connectivity versus adjacency matrix invertibility, recursive 1D midpoint refinement convergence, and intermediate-value / bisection convergence for level-set boundary evaluation (`Neighborhoods.lean`).
  - Rectangular LSQD system assembly (`lsqdMatrix`, `lsqdRhs`), normal equations equivalence, positive definiteness and uniqueness under full column rank, exact consistency for classical solutions, pure Neumann constant-shift nullspace, nodal $L^1$/$L^\infty$ error metrics, and the *a posteriori* jump error estimator (`SystemAssembly.lean`).
  - Matrix row $\ell^1$-equilibration, Tikhonov regularization (`Aᵀ * A + ε • 1`), spectral shift calculus, condition-number damping parameter bounds, and signed Gershgorin spectral conditioning bounds (`Stabilization.lean`).
  - Non-degenerate, full-column-rank 1D ($N = 3, P = 2$) and 2D octofoil ($N = 3, P = 1$) LSQD instantiations verifying interior vicinity containment inside `octofoilDomain`, polar boundary placement on `octofoilBoundary`, positive definite normal matrices, unique least-squares solvability, exact quadratic recovery, and Gershgorin-based Tikhonov conditioning bounds (`Witnesses.lean`).
- **Outside formal scope**:
  - Empirical MATLAB floating-point runtime measurements, Conjugate Gradient / incomplete Cholesky iteration counts, and numerical power-law Estimated Order of Convergence (EOC) fits across multi-split quadtree meshes (Sections 2.3, 4.2–4.5, 5, Table 1, and Figures 2–8) are computational experiments rather than formal mathematical theorems and are not re-executed in Lean.

## Module Structure

| Module | Source Sections | Main Mathematical Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2406_13872.lean`](Papers/arxiv_2406_13872/) | All | Top-level umbrella re-exporting all formalization modules |
| [`EllipticProblem.lean`](Papers/arxiv_2406_13872/EllipticProblem.lean) | Secs. 2.1, 2.3, 4.1–4.4 | Elliptic & Robin operators, pure Neumann shift invariance, 1D/2D benchmarks, square & octofoil domains |
| [`LocalBasis.lean`](Papers/arxiv_2406_13872/LocalBasis.lean) | Secs. 2.1, 2.3, 3.1 | Convex-hull vicinities, 1D/2D centered rescaled polynomial bases, derivatives, Laplacian, reproduction |
| [`Neighborhoods.lean`](Papers/arxiv_2406_13872/Neighborhoods.lean) | Secs. 2.2.2, 2.3, 3, 3.1, 3.3 | Equation counts, connectivity vs. adjacency invertibility, 1D midpoint refinement, boundary bisection |
| [`SystemAssembly.lean`](Papers/arxiv_2406_13872/SystemAssembly.lean) | Secs. 2.1, 2.2.2(i), 3, 4.1, 4.4, 4.6, 5 | Rectangular matrix assembly, normal equations, classical consistency, Neumann nullspace, error estimator |
| [`Stabilization.lean`](Papers/arxiv_2406_13872/Stabilization.lean) | Secs. 2.1, 3.4, 3.5 | Row $\ell^1$-equilibration, Tikhonov spectral shifts, damping formula, Gershgorin conditioning bounds |
| [`Witnesses.lean`](Papers/arxiv_2406_13872/Witnesses.lean) | Secs. 2.3, 3.1, 3.5, 4.1–4.2 | Concrete full-column-rank 1D and 2D octofoil LSQD stencils, exact recovery, conditioning bounds |

## Building and Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2406_13872
lake exe axioms --module Papers.arxiv_2406_13872
```
