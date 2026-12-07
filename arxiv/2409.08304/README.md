# Resilient Infrastructure Network: Sparse Edge Change Identification via $\ell_1$-Regularized Least Squares

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, models, optimization formulations, theorems,
and structural network examples from `arXiv:2409.08304v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified in compiled source claims of Rajasekhar
Anguluri, *Resilient Infrastructure Network: Sparse Edge Change Identification via
$\ell_1$-Regularized Least Squares* (`arXiv:2409.08304v1`), together with formalized
counterexamples and amended theorems under standard Lean axioms.

---

### 1. Nonzero Entry Counts in Subsections V-A, V-B, and Table II

- **Source location**: `arXiv:2409.08304v1`, `main.tex`, Subsection V-A (line 786), Table II
  (lines 790–803), and Subsection V-B (line 806).
- **Source statements**:
  1. For the 8-node, 12-edge synthetic network (Figure 3(a)–(b)) with three edges
     $\{(2,3), (4,1), (7,5)\}$ removed and post-change Laplacian $L_1$ obeying Equation (2),
     Subsection V-A (line 786) states that "$\beta_s$ have six non-zeros (three terms below and on
     the diagonal of $\Delta L$)", and Table II lists the number of nonzeros as $6$ for each of
     $\mathrm{Vec}(\Delta L)$ (dimension $64$), $\beta = \mathrm{Vech}(\Delta L)$ (dimension $36$),
     and $\beta_s$ (dimension $20$).
  2. For 10 removed edges in Subsection V-B (line 806), the text states that "true $\beta$ has at
     most $20$ zeros (ten from off-diagonals and another ten from diagonals of $\Delta L$)"
     (evidently intending nonzeros; even under the intended reading "nonzeros", the sharp upper
     bound is $30$, not $20$).
- **Mathematical analysis**:
  Under Equation (2),
  $$L_{i,j} = \begin{cases} -l_{i,j} & \text{if } i \neq j, \\ \sum_{k \neq i} l_{i,k} & \text{if } i = j, \end{cases}$$
  removing an undirected edge $\{u, v\}$ ($u \neq v$) with positive weight $w(\{u, v\}) > 0$
  changes two off-diagonal entries of $\Delta L = L_1 - L_0$ (one in the strict upper triangle and
  one in the strict lower triangle) and decreases the diagonal entries at **both** endpoint
  vertices $u$ and $v$. For any removed edge set $R \subseteq E(G)$ with positive weights, letting
  $V(R)$ be the set of vertices incident to at least one edge in $R$:
  $$\|\beta\|_0 = \|\mathrm{Vech}(\Delta L)\|_0 = \|\beta_s\|_0 = |R| + |V(R)|,$$
  $$\|\mathrm{Vec}(\Delta L)\|_0 = \|\Delta L\|_0 = 2 |R| + |V(R)|.$$
  - For $R = \{\{2,3\}, \{4,1\}, \{7,5\}\}$ in Subsection V-A, the three removed edges are pairwise
    vertex-disjoint with $|V(R)| = 6$ ($\{1, 2, 3, 4, 5, 7\}$). Thus, for every positive weight
    assignment, the Table II ambient dimensions ($64, 36, 20$) hold as stated, while
    $\|\beta\|_0 = \|\beta_s\|_0 = 3 + 6 = 9 \neq 6$ and
    $\|\mathrm{Vec}(\Delta L)\|_0 = 2 \cdot 3 + 6 = 12 \neq 6$.
  - For $|R| = 10$ in Subsection V-B, $|V(R)| \le 20$ gives $\|\beta\|_0 = 10 + |V(R)| \le 30$,
    and any 10 pairwise vertex-disjoint edges (e.g., 10 alternating edges of the 20-node cycle
    $C_{20}$) achieve $\|\beta\|_0 = 30 > 20$.
- **Lean counterexamples and amended theorems**:
  - Table II counterexample on the exact Figure 3 8-node, 12-edge network:
    `Papers.arxiv_2409_08304.syntheticGraph_table2_discrepancy_counterexample` in
    `Papers/arxiv_2409_08304/SimulationsAndExamples.lean`.
  - Exact repaired counts and dimensions for Figure 3 / Table II:
    `Papers.arxiv_2409_08304.syntheticGraph_table2_exact_nonzeros` and
    `Papers.arxiv_2409_08304.syntheticGraph_table2_dimensions` in
    `Papers/arxiv_2409_08304/SimulationsAndExamples.lean`.
  - Subsection V-B 10-edge counterexample ($30 > 20$) and sharp repaired upper bound ($\le 30$):
    `Papers.arxiv_2409_08304.ten_edge_removal_exceeds_twenty_counterexample` and
    `Papers.arxiv_2409_08304.ten_edge_removal_nonzeros_le_thirty` in
    `Papers/arxiv_2409_08304/SimulationsAndExamples.lean`.
  - General sparsity formulas for arbitrary simple graphs:
    `Papers.arxiv_2409_08304.vecL0Norm_vech_laplacianDiff_deleteEdges`,
    `Papers.arxiv_2409_08304.vecL0Norm_reducedVec_laplacianDiff_deleteEdges`, and
    `Papers.arxiv_2409_08304.vecL0Norm_vec_laplacianDiff_deleteEdges` in
    `Papers/arxiv_2409_08304/SimulationsAndExamples.lean`.

---

### 2. Potential Sign Discrepancy in Subsection II-A (`main.tex:347–349` vs. Equation (1))

- **Source location**: `arXiv:2409.08304v1`, `main.tex`, Subsection II-A (lines 331,
  347–350, and Equation (1), line 367).
- **Source statement**: Lines 347–349 list $A^\top w = f$, $e = -A u$, and $w = C e$, and line 367
  combines them into Equation (1) $f(t) = A^\top C A u(t) = L u(t)$ with positive conductances
  $C = \mathrm{diag}(c)$ ($c > 0$) and positive semidefinite Laplacian $L = A^\top C A$.
- **Mathematical analysis**:
  Substituting $e = -A u$ and $w = C e$ into $A^\top w = f$ yields $f = -A^\top C A u = -L u$,
  which disagrees with $f = L u$ whenever $L u \neq 0$. Equation (1) ($f = L u$) follows under
  either the sign-consistent potential law $e = A u$ with $A^\top w = f$ or under the sign-consistent
  flow-balance law $A^\top w = -f$ with $e = -A u$.
- **Lean counterexample and amended theorems**:
  - Concrete 2-node, 1-edge positive-conductance counterexample showing that the literal triple
    $A^\top w = f$, $e = -A u$, $w = C e$ violates $f = A^\top C A u$:
    `Papers.arxiv_2409_08304.kirchhoff_sign_discrepancy_counterexample` in
    `Papers/arxiv_2409_08304/NetworkModel.lean`.
  - Sign-consistent derivations of Equation (1) and the negative-sign identity:
    `Papers.arxiv_2409_08304.equilibrium_from_kirchhoff`,
    `Papers.arxiv_2409_08304.equilibrium_from_kirchhoff_neg`, and
    `Papers.arxiv_2409_08304.neg_equilibrium_of_neg_potential` in
    `Papers/arxiv_2409_08304/NetworkModel.lean`.

## Source & Attribution

- **Title**: *Resilient Infrastructure Network: Sparse Edge Change Identification via L1-Regularized Least Squares*
- **Author(s)**: Rajasekhar Anguluri
- **Copyright**: Copyright © 2024 Rajasekhar Anguluri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.08304 (`arXiv:2409.08304v1`); arXiv cs.SI (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview and Scope

This directory formalizes the mathematical content of `arXiv:2409.08304v1` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external
megatheorems. Empirical numerical experiments and solver plots in Section V (MATLAB/CVX accuracy
curves for the 8-node network and IEEE 118-bus grid) are not theorems and are outside formal proof
scope; all mathematical definitions, equations, optimization models, theorems, exact Figure 3
graph/sparsity structures, and formalization notes counterexamples are formalized:

1. **Steady-State Infrastructure Network Model (`Papers/arxiv_2409_08304/NetworkModel.lean`)**:
   - Built on canonical `SimpleGraph V`, `SimpleGraph.deleteEdges`, `SimpleGraph.weightedLapMatrix`,
     `SimpleGraph.edgeIncidenceMatrix`, and `ElectricalNetwork.busSusceptanceMatrix`.
   - Oriented incidence matrix $A \in \{-1, 0, 1\}^{|E| \times |V|}$ (`networkIncidenceMatrix`),
     proving $(A u)_e = u(\mathrm{dst}(e)) - u(\mathrm{src}(e))$ and $A \mathbf{1} = 0$
     (`networkIncidenceMatrix_mulVec_ones`).
   - Diagonal conductance matrix $C = \mathrm{diag}(c)$ (`weightMatrix`), symmetric pairwise edge
     weights $l_{i,j}$ (`edgeWeight`), Kirchhoff flow and potential laws (`KirchhoffFlowLaw`,
     `KirchhoffPotentialLaw`), constitutive Ohm/Hooke laws (`ConstitutiveLaw`), and
     orientation-independent Laplacian factorization $A^\top C A = L$
     (`transpose_networkIncidenceMatrix_mul_weightMatrix_mul`,
     `transpose_edgeIncidenceMatrix_mul_eq_weightedLapMatrix`,
     `busSusceptanceMatrix_eq_weightedLapMatrix`).
   - Steady-state equilibrium **Equation (1)** (`equilibrium_from_kirchhoff`,
     `equilibrium_from_kirchhoff_neg`, `neg_equilibrium_of_neg_potential`, and sign-discrepancy
     counterexample `kirchhoff_sign_discrepancy_counterexample`), entrywise Laplacian formula
     **Equation (2)** (`weightedLapMatrix_apply_eq`), positive semidefiniteness
     (`posSemidef_weightedLapMatrix`), specialization to Mathlib's `SimpleGraph.lapMatrix`
     (`weightedLapMatrix_ones_eq_lapMatrix`), and off-diagonal sparsity characterization
     (`weightedLapMatrix_ne_zero_iff_adj`).
   - Post-change equilibrium **Equation (3)** (`postChange_equilibrium_eq`,
     `noisy_postChange_equilibrium_eq`) and edge-removal Laplacian perturbation formulas
     (`laplacianDiff`, `laplacianDiff_deleteEdges_eq`, `laplacianDiff_deleteEdges_apply_of_ne`,
     `laplacianDiff_deleteEdges_apply_self`).

2. **Vectorized and Reduced Error-in-Variables Models (`Papers/arxiv_2409_08304/VectorizedEIV.lean`)**:
   - Discrete-time horizon trajectory matrices $U_T, F_T, \tilde{U}_T, \tilde{F}_T, \Delta U_T,
     \Delta F_T \in \mathbb{R}^{V \times \tau}$ (`trajectoryMatrix`), matrix equilibrium
     **Equation (4)** (`matrix_equilibrium_iff`), and matrix EIV **Equation (5)** (`IsMatrixEIV`,
     `matrix_eiv_of_equilibrium`).
   - Matrix counting norm $\|\Delta L\|_0 \le |V|^2$ (Assumption III.1, `matrixL0Norm`,
     `matrixL0Norm_le_sq`), matrix $\ell_1$ norm `matrixL1Norm`, Frobenius norm
     $\|A\|_F = \sqrt{\mathrm{tr}(A A^\top)}$ (`frobeniusNormSq`, `frobeniusNorm`), and naive sparse
     TLS objectives in **Equation (6)** (`IsNaiveSparseTLSFeasible`, `naiveL0TLSCost`,
     `naiveL1TLSCost`, `IsNaiveL0TLSMinimizer`, `IsNaiveL1TLSMinimizer`).
   - Full Kronecker vectorization **Equation (7)** (`vec_mul_eq_kronecker_mulVec`,
     `full_vectorized_eiv_eq`).
   - Canonical `Matrix.HalfVecIdx V` of cardinality $n(n+1)/2$, `Matrix.vech`,
     `Matrix.duplicationMatrix` $D$, and `Matrix.eliminationMatrix` $E$, plus strict off-diagonal
     half-vectorization indices `StrictHalfVecIdx V` of cardinality $n(n-1)/2$
     (`card_strictHalfVecIdx_fin`) and uniqueness of $D$ (`eq_duplicationMatrix_of_mulVec_vech`).
   - **Table I** definitions (`designMatrix`, `designErrorMatrix`, `beta0`, `betaVec`,
     `responseVec`, `responseErrorVec`), equivalence between the matrix EIV Equation (5) and the
     compact EIV **Equation (8)** (`compact_eiv_iff_matrix_eiv`), support preservation under edge
     removals (`vech_laplacianDiff_deleteEdges_eq_zero_of_vech_eq_zero`), permutation-partition
     matrix $\Gamma$ (footnote 4, `supportPartitionMatrix`,
     `supportPartitionMatrix_mulVec_zero_pad`), the minimal reduced-order EIV **Equation (9)**
     (`reduced_eiv_eq_of_support_subset`, `reduced_eiv_iff_compact_eiv`), exact support dimension
     `card_vechSupport_weightedLapMatrix_of_no_isolated`, and the IEEE 118-bus dimension reduction
     (`ieee118_dimension_reduction`: $7021$ to $476$).

3. **Sparse TLS Reformulation and LASSO Estimator (`Papers/arxiv_2409_08304/SolutionStrategies.lean`)**:
   - Built on canonical `Matrix.vecL2NormSq`, `Matrix.vecL1Norm`, `Optimization.weightedLassoObj`,
     and `Optimization.IsWeightedLassoMin`.
   - Constrained sparse Total Least Squares **Problem (P.1)** (`IsTLSFeasible`, `sparseTLSCost`,
     `IsSparseTLSMinimizer`), non-equivalence witness relative to Equation (6)
     (`sparseTLSCost_ne_naiveL1TLSCost_witness`), and the unconstrained objective **Equation (10)**
     (`reducedTLSCost`, `IsReducedTLSMinimizer`).
   - Kronecker-pseudoinverse proof formalization for **Equation (11)**: augmented matrix
     $[\Delta X \;\; \Delta y]$ (`tlsAugmentedMatrix`), Kronecker constraint matrix
     $G(\beta) = ([(\beta_0 + \beta)^\top \;\; -1] \otimes I)$ (`tlsConstraintMatrix`,
     `tlsConstraintMatrix_eq_kronecker`), $G(\beta) G(\beta)^\top = (1 + \|\beta_0 + \beta\|_2^2) I$
     (`tlsConstraintMatrix_mul_transpose`), right Moore–Penrose pseudoinverse
     $G^\dagger(\beta) = (1 + \|\beta_0 + \beta\|_2^2)^{-1} G(\beta)^\top$ (`tlsPseudoinverse`),
     and all four Moore–Penrose axioms (`tlsPseudoinverse_moorePenrose`).
   - **Theorem IV.1**: closed-form optimal perturbations $\Delta y^*(\beta)$ (`optimalDeltaY`) and
     $\Delta X^*(\beta)$ (`optimalDeltaX`), exact Pythagorean orthogonal decomposition
     (`sparseTLSCost_eq_reducedTLSCost_add_sq_dist`), global minimizer equivalence
     (`sparseTLS_isMin_iff_reducedTLS_isMin`, `exists_sparseTLS_min_iff_reducedTLS_isMin`), infimum
     equivalence (`sInf_sparseTLSCost_eq_sInf_reducedTLSCost`), coercive minimizer existence for
     $\lambda > 0$ (`exists_isReducedTLSMinimizer`, `exists_isSparseTLSMinimizer`), and
     non-convexity of Equation (10) for every $\lambda \in \mathbb{R}$
     (`not_convexOn_reducedTLSCost`).
   - Small-design-error linear regression **Equation (12)** (`zero_designError_eiv_iff`),
     **Problem (P.2)** LASSO estimator **Equation (13)** (`lassoCost`, `lassoCost_eq_weightedLassoObj`,
     `isLASSOMinimizer_iff_isWeightedLassoMin`), convexity (`convexOn_lassoCost`), minimizer
     existence (`exists_isLASSOMinimizer`), and noiseless recovery (`isLASSOMinimizer_of_noiseless`).

4. **Simulation Metrics and Synthetic Network Analysis (`Papers/arxiv_2409_08304/SimulationsAndExamples.lean`)**:
   - Support-recovery confusion counts (`truePositiveCount`, `trueNegativeCount`,
     `falseNegativeCount`, `falsePositiveCount`) and summary accuracy measure $\mathrm{acc}$
     (`accuracyMeasure`), proving $0 \le \mathrm{acc} \le 1$ and $\mathrm{acc} = 1 \iff
     \mathrm{supp}(\hat{\beta}) = \mathrm{supp}(\beta)$ (`accuracyMeasure_eq_one_iff_same_support`).
   - General exact sparsity count formulas under `SimpleGraph.deleteEdges`
     (`vecL0Norm_vech_laplacianDiff_deleteEdges`,
     `vecL0Norm_reducedVec_laplacianDiff_deleteEdges`,
     `vecL0Norm_vec_laplacianDiff_deleteEdges`), plus the Subsection V-B 10-edge upper bound
     (`ten_edge_removal_nonzeros_le_thirty`) and concrete 20-node counterexample achieving
     $\|\beta\|_0 = 30 > 20$ (`ten_edge_removal_exceeds_twenty_counterexample`).
   - Exact Figure 3(a)–(b) 8-node, 12-edge synthetic graph (`syntheticEdges`, `syntheticGraph`) with
     removed edges $\{(2,3), (4,1), (7,5)\}$ (`syntheticRemovedEdges`), verifying the exact
     Figure 3(b) sparsity pattern (`syntheticGraph_fig3b_sparsity_pattern`), **Table II**
     dimensions ($64, 36, 20$ in `syntheticGraph_table2_dimensions`), exact repaired nonzero counts
     ($12, 9, 9$ in `syntheticGraph_table2_exact_nonzeros` and
     `syntheticGraph_table2_discrepancy_counterexample`; see `## Formalization Notes`), and
     end-to-end Section II–V pipeline verification over $T = 30$ (`syntheticGraph_end_to_end_pipeline`).

## Section-to-Module Mapping

| Paper Section | Key Results / Equations | Lean Module |
|:--- |:--- |:--- |
| Section II: Model and Definitions | Equations (1)–(3), Assumption II.1 | `Papers/arxiv_2409_08304/NetworkModel.lean` |
| Section III: Sparse Linear Model Formulation | Equations (4)–(9), Assumption III.1, Table I | `Papers/arxiv_2409_08304/VectorizedEIV.lean` |
| Section IV: Solution Strategies | Problem (P.1), Theorem IV.1, Equations (10)–(13), Problem (P.2) | `Papers/arxiv_2409_08304/SolutionStrategies.lean` |
| Section V: Simulations | Subsection V-A, Table II, Subsection V-B | `Papers/arxiv_2409_08304/SimulationsAndExamples.lean` |
| Umbrella Export | All sections | `Papers/arxiv_2409_08304.lean` |
