# Formalization of `arXiv:2410.03014v2`: Unified Sparse Polyhedral Regression and Coordinate Descent for BVLS/NNLS

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record six mathematical discrepancies identified in the compiled LaTeX source of
James Yang and Trevor Hastie, *"A Fast Coordinate Descent Method for High-Dimensional Non-Negative
Least Squares using a Unified Sparse Regression Framework"* (`arXiv:2410.03014v2`), together with
the verified Lean counterexamples in `Papers/arxiv_2410_03014/Errata.lean` and the repaired
formalizations in `Papers/arxiv_2410_03014/`.

### 1. Topological Interior of a Half-Space Polyhedron (Lemma 7.1)

- **Compiled statement**: For a polyhedron $\mathcal{P} = \{x \in \mathbb{R}^p : Ax \le b\}$,
  Lemma 7.1 asserts $\operatorname{int}(\mathcal{P}) = \{x \in \mathcal{P} : Ax < b\}$ without
  requiring the rows $a_i$ of $A$ to be nonzero (even though Definition 3.1 explicitly
  distinguishes nonzero constraints $a_i \neq \mathbf{0}$).
- **Note**: When $A$ contains a zero row $a_i = \mathbf{0}$ with $b_i = 0$, the inequality
  $a_i^\top x \le b_i$ holds identically on $\mathbb{R}^p$ while $a_i^\top x < b_i$ is always
  false, so $\{x \in \mathcal{P} : Ax < b\} = \emptyset$ even when $\operatorname{int}(\mathcal{P})$
  is nonempty (e.g., $\mathcal{P} = \mathbb{R}^1$ for $A = [0], b = [0]$).
- **Counterexample**:
  `Papers.arxiv_2410_03014.erratum_polyhedron_interior_counterexample` (`Errata.lean`).
- **Amended formalization**: `Papers.arxiv_2410_03014.interior_polyhedron_eq` restricts the
  strict inequality condition to nonzero rows (`A i ≠ 0 → (A *ᵥ x) i < b i`), while
  `Papers.arxiv_2410_03014.interior_polyhedron_eq_of_row_ne_zero` recovers the unguarded
  characterization when every row of $A$ is nonzero.

### 2. Boundary Ray Intersection from an Interior Point (Lemma 7.4)

- **Compiled statement**: For a polyhedron $\mathcal{P} = \{x \in \mathbb{R}^p : Ax \le b\}$ with
  nonempty interior, $y \in \operatorname{int}(\mathcal{P})$, and $v \in \mathbb{R}^p$,
  Lemma 7.4 asserts $v \notin \operatorname{Null}(A)$ if and only if there exists $t \neq 0$ such
  that $w = y + tv \in \mathcal{P}$ binds at least one constraint of $A$.
- **Note**: If $A$ has a zero row $a_i = \mathbf{0}$ with $b_i = 0$ (and another nonzero
  row so that $\operatorname{int}(\mathcal{P}) \neq \emptyset$ and
  $\operatorname{Null}(A) \neq \{\mathbf{0}\}$), any nonzero $v \in \operatorname{Null}(A)$
  satisfies $a_i^\top (y + tv) = 0 = b_i$ for all $t \neq 0$, falsifying the reverse implication
  unless the bound constraint is required to be nonzero.
- **Counterexample**:
  `Papers.arxiv_2410_03014.erratum_polyhedron_intersect_counterexample` (`Errata.lean`).
- **Amended formalization**: `Papers.arxiv_2410_03014.polyhedron_intersect_iff` requires the
  bound row to satisfy `A i ≠ 0`, and
  `Papers.arxiv_2410_03014.polyhedron_intersect_iff_of_row_ne_zero` states the unguarded
  equivalence when every row of $A$ is nonzero.

### 3. Transversal Local Uniqueness on Active Faces (Theorem 3.8)

- **Compiled statement**: Under the hypotheses of Theorem 3.5 and
  $\operatorname{rank}(A) - \operatorname{rank}(A_S) \ge \dim(\mathcal{P}) - \operatorname{rank}(QV)$,
  Theorem 3.8 asserts that any sparse representation $w$ binding a set $T$ of at least
  $\dim(\mathcal{P}) - \operatorname{rank}(QV)$ constraints of $A_{-S}$ is the unique element in
  $\mathcal{P} \cap \{w' : (A_{-S})_T w' = (b_{-S})_T\}$ satisfying $Qw' = x$.
- **Note**: Even when $(A_{-S})_T$ has full row rank and $|T| = \dim(\mathcal{P}) - \operatorname{rank}(QV)$,
  the row space of $(A_{-S})_T V$ can intersect the row space of $QV$ nontrivially, i.e.,
  $\operatorname{Null}(QV) \cap \operatorname{Null}((A_{-S})_T V) \neq \{\mathbf{0}\}$. Any
  nonzero $u$ in that joint kernel yields distinct points $w' = w + tVu \in \mathcal{P} \cap \mathcal{T}$
  with $Qw' = Qw$.
- **Counterexample**:
  `Papers.arxiv_2410_03014.erratum_local_uniqueness_counterexample` (`Errata.lean`).
- **Amended formalization**: `Papers.arxiv_2410_03014.caratheodory_hull_local_uniqueness`
  assumes the transversal joint-kernel condition
  `ker (Q * V) ⊓ ker ((A_{-S})_T * V) = ⊥`, and
  `Papers.arxiv_2410_03014.exists_locally_unique_caratheodory_hull` proves the existence of a
  sparse witness $w$ and full-row-rank active index set $T$ of size
  $\dim(\mathcal{P}) - \operatorname{rank}(QV)$ for which uniqueness holds.

### 4. Half-Space Presentation of the Probability Simplex (Corollary 3.6)

- **Compiled proof**: In the proof of Carathéodory's theorem for convex combinations
  (Corollary 3.6), the probability simplex is written as
  $\mathcal{P} = \{w \in \mathbb{R}^p : Aw \le b\}$ with
  $A = \begin{bmatrix} \mathbf{1}^\top \\ -I \end{bmatrix}$ and
  $b = \begin{bmatrix} 1 \\ \mathbf{0} \end{bmatrix}$, claiming $S = \{1\}$ and
  $\dim(\mathcal{P}) = p - 1$.
- **Note**: The system $\mathbf{1}^\top w \le 1, -w \le \mathbf{0}$ defines the solid
  simplex rather than the probability simplex $\mathbf{1}^\top w = 1, w \ge \mathbf{0}$: since
  $w = \mathbf{0}$ satisfies $\mathbf{1}^\top \mathbf{0} = 0 < 1$, its maximal affine constraint
  set is empty ($S = \emptyset$) and its polyhedral dimension is $p$ rather than $p - 1$.
- **Counterexample**:
  `Papers.arxiv_2410_03014.erratum_simplex_representation_counterexample` (`Errata.lean`).
- **Amended formalization**: `Papers.arxiv_2410_03014.caratheodory_convex` (`MainTheorems.lean`)
  includes both inequalities $\mathbf{1}^\top w \le 1$ and $-\mathbf{1}^\top w \le -1$, giving
  $\dim(\mathcal{P}) = p - 1$.

### 5. Orthant Reparametrization Lower Bound in Box-Constrained Lasso (Corollary 3.13)

- **Compiled proof**: In the orthant reparametrization of box-constrained lasso (Corollary 3.13)
  over $\ell \le \beta \le u$, each orthant piece is written with box constraints
  $\mathbf{0} \le \beta \le \tilde{u}^j$ and $\mathbf{1}^\top \beta \le C$.
- **Note**: Setting the transformed lower bound to $\mathbf{0}$ rather than
  $\max(\ell_k, 0)$ (when $D^j_{kk} = 1$) or $\max(-u_k, 0)$ (when $D^j_{kk} = -1$) allows
  $\beta_k = 0$ even when $\ell_k > 0$, producing a transformed minimizer whose mapped point
  $D^j \beta$ violates $\ell \le D^j \beta$.
- **Counterexample**:
  `Papers.arxiv_2410_03014.erratum_box_lasso_reparametrization_counterexample` (`Errata.lean`).
- **Amended formalization**: `Papers.arxiv_2410_03014.lasso_box_sparse` (`LassoModels.lean`)
  uses the sharp orthant lower bound `if 0 ≤ β₀ j then max (ℓ j) 0 else max (-u j) 0`.

### 6. Piecewise BVLS KKT Branch for Fixed Coordinates (Eq. (33))

- **Compiled statement**: With standing bounds $\ell \le u$ (Section 4), the
  piecewise KKT optimality condition in Eq. (33) states that for all $i \in [p]$,
  $\partial_i f(\beta) \in [0, \infty)$ when $\beta_i = \ell_i$,
  $\partial_i f(\beta) = 0$ when $\beta_i \in (\ell_i, u_i)$, and
  $\partial_i f(\beta) \in (-\infty, 0]$ when $\beta_i = u_i$.
- **Note**: When $\ell_i = u_i$, any feasible vector satisfies $\beta_i = \ell_i = u_i$, so
  the first branch requires $\partial_i f(\beta) \ge 0$ even though no feasible perturbation exists
  and the unique feasible point is globally optimal regardless of the sign of $\partial_i f(\beta)$
  (whereas the violation formula Eq. (34) gives $\delta_i = 0$).
- **Counterexample**:
  `Papers.arxiv_2410_03014.erratum_bvls_kkt_fixed_bound_counterexample` (`Errata.lean`).
- **Amended formalization**: `Papers.arxiv_2410_03014.isExtBVLSSol_iff_kkt` /
  `Papers.arxiv_2410_03014.isBVLSSol_iff_kkt` and
  `Papers.arxiv_2410_03014.isExtBVLSSol_iff_violations_eq_zero` /
  `Papers.arxiv_2410_03014.isBVLSSol_iff_violations_eq_zero` (`Algorithm.lean`) state the exact
  directional KKT conditions valid for all $\ell \le u$, while
  `Papers.arxiv_2410_03014.isExtBVLSSol_iff_piecewise_kkt` /
  `Papers.arxiv_2410_03014.isBVLSSol_iff_piecewise_kkt` establish the three-branch piecewise
  form under strict bounds `∀ i, ℓ i < u i`.

### 7. Extended-Real BVLS Bounds, Feasibility Guards, and Unconstrained Initialization (Section 4)

- **Compiled statement**: Section 4 (`algorithm.tex:5–9`, Algorithm 1, lines 198–205) takes
  extended-real bounds $\ell \le u \in \overline{\mathbb{R}}^p$ and initializes
  $\beta_i = \ell_i$ if $|\ell_i| < |u_i|$ and $u_i$ otherwise, claiming $\beta$ is always
  initialized at a vertex of the box closest to zero entry-wise.
- **Note**: For the feasible box $\{\beta \in \mathbb{R}^p : \ell \le \beta \le u\}$ to be
  nonempty in $\mathbb{R}^p$, each coordinate must avoid degenerate infinite singletons
  ($\ell_i < +\infty$ and $-\infty < u_i$). Moreover, on a completely unconstrained coordinate
  $(\ell_i, u_i) = (-\infty, +\infty)$, $|\ell_i| = |u_i| = +\infty$, so the literal formula
  selects $u_i = +\infty \notin \mathbb{R}$ and no vertex exists (the closest real point to $0$ is
  $0$). Likewise, the sparsity bound `(extBvlsInteriorSupport ℓ u βhat).card ≤ X.rank` in
  `extBvls_sparse` requires at least one finite endpoint (`ℓ i ≠ ⊥ ∨ u i ≠ ⊤`) on each
  coordinate, since unconstrained coordinates have no boundary constraints.
- **Formalization**: `IsExtBVLSSol`, `extBvlsInteriorSupport`, `extBvlsViolation`, `extBvlsInit`,
  and `extBvlsCoordUpdate` (`Defs.lean`) formalize Section 4 directly on `ℓ, u : p → EReal`, with
  `extBvlsInit` defaulting to `0` on unconstrained coordinates `(ℓ i = ⊥ ∧ u i = ⊤)`, and
  `Algorithm.lean` derives both the finite-bound `IsBVLSSol` results and the NNLS KKT equivalence
  `isNNLSSol_iff_kkt` (`ℓ = 0, u = ⊤`) from the extended-real Section 4 theorems.

## Source & Attribution

- **Title**: *A Fast Coordinate Descent Method for High-Dimensional Non-Negative Least Squares using a Unified Sparse Regression Framework*
- **Author(s)**: James Yang, Trevor Hastie
- **Copyright**: Copyright © 2024 James Yang, Trevor Hastie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.03014 (`arXiv:2410.03014v2`); arXiv stat.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **100% of the mathematical definitions, background lemmas, main theorems,
sparse regression corollaries, and BVLS/NNLS coordinate descent optimality/update/termination
results** in Sections 3–4 and Appendix A of `arXiv:2410.03014v2`, proved under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external
axioms.

Section 5 (`experiments.tex`) reports empirical runtime/objective benchmarks on simulated Gaussian
data and carbon-monoxide spike deconvolution on the UCI Air Quality dataset; those empirical plots
and numerical experiments lie outside the mathematical theorem inventory. Six compiled statement
discrepancies in `arXiv:2410.03014v2` are documented with compiling counterexamples in
`## Formalization Notes` and `Papers/arxiv_2410_03014/Errata.lean`.

## Module Map

- `Papers/arxiv_2410_03014/Defs.lean`: definitions and `@[simp]`/`_def` APIs for half-space
  polyhedra (`polyhedronSet`), binding constraints (`BindsConstraint`, `BindsKConstraints`),
  maximal affine constraint sets (`maxAffineSet`), polyhedral dimension (`polyhedronDim`),
  polyhedral hulls (`polyhedronHull`, `IsPolyhedronCombination`), least-squares objectives, sparse
  regression solution predicates (`IsPolyhedralRegSol`, `IsNNLSSol`, `IsBVLSSol`, `IsExtBVLSSol`,
  `IsISLSSol`, `IsSLSSol`, `IsLassoSol`, `IsBoxLassoSol`), and BVLS/NNLS coordinate descent
  quantities (`bvlsGrad`, `erealAbs`, `bvlsViolation`, `extBvlsViolation`, `bvlsInit`,
  `extBvlsInit`, `bvlsCoordUpdate`, `extBvlsCoordUpdate`).
- `Papers/arxiv_2410_03014/MainTheorems.lean`: polyhedral background (`interior_polyhedron_eq`,
  `polyhedron_decomposition`, `polyhedronHull_isPolyhedron`, `polyhedronHull_isConvexPolyhedron`,
  `polyhedron_intersect_iff`, `exists_fullColRank_ker_submatrix`, `polyhedron_low_rank_reduction`),
  active-constraint Carathéodory sparsity (`caratheodory_hull_full`, `caratheodory_hull_full_rank`,
  `caratheodory_hull`), convex and conical Carathéodory corollaries (`caratheodory_convex`,
  `caratheodory_conical`), sparse polyhedral regression attainment (`polyhedral_regression_sparse`),
  and transversal local uniqueness (`caratheodory_hull_local_uniqueness`,
  `exists_locally_unique_caratheodory_hull`, `localUniqueness_rank_cond_iff`).
- `Papers/arxiv_2410_03014/BoxReduction.lean`: shared matrix-rank, diagonal sign-flip, and
  box-constrained inequality-simplex (`box_isls_sparse`) reduction theorems.
- `Papers/arxiv_2410_03014/SparseModels.lean`: existence of sparse solutions for NNLS
  (`nnls_sparse`, plus canonical bridges `isNNLSSol_iff_nnls_isPrimalOptimal` and
  `nnls_isPrimalOptimal_sparse`), finite and extended-real BVLS (`bvls_sparse`, `extBvls_sparse`),
  ISLS (`isls_sparse`), and SLS (`sls_sparse`).
- `Papers/arxiv_2410_03014/LassoModels.lean`: existence of sparse solutions for $\ell_1$-penalized
  lasso (`lasso_sparse`, plus canonical bridges `lasso_isWeightedLassoMin_sparse` and
  `matrix_isLassoMinimizer_sparse`) and box-constrained lasso (`lasso_box_sparse`).
- `Papers/arxiv_2410_03014/Algorithm.lean`: quadratic loss identities (`leastSquaresLoss_add`,
  `leastSquaresLoss_sub_eq`, `leastSquaresLoss_update`), extended-real and specialized KKT
  optimality characterizations (`isExtBVLSSol_iff_kkt`, `isExtBVLSSol_iff_violations_eq_zero`,
  `isExtBVLSSol_iff_piecewise_kkt`, `isBVLSSol_iff_kkt`, `isBVLSSol_iff_violations_eq_zero`,
  `isBVLSSol_iff_piecewise_kkt`, `isNNLSSol_iff_kkt`), closed-form 1D coordinate update optimality
  and strict descent (`extBvlsCoordUpdate_mem_Icc`, `extBvlsCoordUpdate_minimizes`,
  `extBvlsCoordUpdate_eq_self_iff`, `leastSquaresLoss_extBvlsCoordUpdate_lt`,
  `bvlsCoordUpdate_mem_Icc`, `bvlsCoordUpdate_minimizes`, `bvlsCoordUpdate_eq_self_iff`,
  `leastSquaresLoss_bvlsCoordUpdate_lt`), vertex initialization (`extBvlsInit_mem_Icc`,
  `extBvlsInit_isVertex`, `extBvlsInit_min_abs`, `bvlsInit_mem_Icc`, `bvlsInit_isVertex`,
  `bvlsInit_min_abs`), and working-set outer loop termination bounds
  (`exists_compl_violation_of_ext_subproblem_optimal`, `isExtBVLSSol_of_workingSet_eq_univ`,
  `exists_compl_violation_of_subproblem_optimal`, `isBVLSSol_of_workingSet_eq_univ`,
  `workingSet_strictly_increasing_chain_bound`).
- `Papers/arxiv_2410_03014/Errata.lean`: six verified Lean counterexamples to the unguarded
  statements in `arXiv:2410.03014v2`.
- `Papers/arxiv_2410_03014/Witnesses.lean`: concrete non-degenerate high-dimensional domain
  witnesses for polyhedral Carathéodory sparsity, local uniqueness, sparse regression models, and
  finite/mixed-box extended-real coordinate descent updates
  (`witness_extBvls_mixed_box_coord_descent`).

## Reusable Library Extensions

General polyhedral geometry and active-constraint Carathéodory theory are factored into
paper-independent modules under `PaperLib/Optimization/Convex/PolyhedralRegression/`:

- `PaperLib/Optimization/Convex/PolyhedralRegression/Basic.lean`: binding and maximal affine
  constraint sets, polyhedral dimension `Matrix.polyhedronDim`, polyhedral hulls
  `Matrix.polyhedronHull`, topological interior, maximal affine decomposition, subspace coordinate
  reduction, and polyhedrality of linear images via Minkowski–Weyl duality.
- `PaperLib/Optimization/Convex/PolyhedralRegression/Sparsity.lean`: ray-hitting boundary
  characterizations, full-row-rank active-constraint Carathéodory sparsity for polyhedral hulls,
  transversal local uniqueness on active faces, and sparse polyhedral least-squares attainment.
