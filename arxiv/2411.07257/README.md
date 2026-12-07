# Fuzzy Clustering with Generalized Capacity Constraints (`arXiv:2411.07257v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Roger Macêdo, *Advanced Algebraic
Manipulation Techniques in Quadratic Programming for Fuzzy Clustering with Generalized Capacity
Constraints* (`arXiv:2411.07257v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record five mathematical discrepancies encountered while formalizing
Roger Macêdo, *Advanced Algebraic Manipulation Techniques in Quadratic Programming for Fuzzy
Clustering with Generalized Capacity Constraints*, `arXiv:2411.07257v1`
(`algebric_fuzzy__5_.tex`). Every counterexample below is
verified in Lean 4 on genuine Euclidean and matrix carriers satisfying all standing assumptions
of the preprint (`Papers/arxiv_2411_07257/Errata.lean`), and each affected result is proved in
amended form under standard Lean axioms.

---

### 1. Intermediate algebraic step in the proof of Lemma 2.1

- **Source location (`arXiv:2411.07257v1`)**: Section 2.3, proof of Lemma 2.1 (*Non-Empty
  Feasible Set*), `algebric_fuzzy__5_.tex`, lines 162–185 (equation (15) at line 183).
- **Note**: The lemma statement itself holds (and is proved constructively in
  `Defs.lean` via $u_{ij} = \mu_i / \sum_k \mu_k$, which also works when some weights vanish).
  In the preprint's proof, however, line 165 defines
  $u_{ij} = (\mu_i z_j^{-1}) / (\sum_{k=1}^g \mu_k z_j^{-1})$ and equation (15) at line 183
  rewrites $\sum_{j=1}^n u_{ij} z_j$ as $(\mu_i n) / (\sum_{k=1}^g \mu_k z_j^{-1}) = \mu_i$,
  pulling a $j$-dependent denominator out of the summation over $j$. For non-uniform weights
  this intermediate expression depends on $j$ and does not equal $\mu_i$.
- **Lean counterexample**: `Papers.arxiv_2411_07257.erratum_lemma2_1_proof_identity`
  (`g = 2`, `n = 2`, `z = (1, 3)`, `μ = (2, 2)`): for `i = 0`, the intermediate ratio evaluates
  to `1` at `j = 0` and `3` at `j = 1`, neither of which equals `μ_0 = 2`.
- **Amended proof**: `Papers.arxiv_2411_07257.isFeasible_proportionalMembership` and
  `Papers.arxiv_2411_07257.feasibleSet_nonempty` (`Defs.lean`).

---

### 2. Kronecker product order for row-major vectorization of `H`

- **Source location (`arXiv:2411.07257v1`)**: Section 3.4.1 (*Vectorization and Matrix
  Formulation*), `algebric_fuzzy__5_.tex`, lines 262–278 (equation (31) at line 270).
- **Note**: Line 262 defines the row-major vectorization $v_t = u_{ij}$ with
  $t = (i - 1)n + j$, but equation (31) at line 270 writes the membership-sum block of $H$ as
  $I_n \otimes e_g^\top$ (and leaves the weight block $Z^\top$ implicit). Under row-major
  indexing, $I_n \otimes e_g^\top$ sums contiguous blocks of length $g$ rather than summing
  across clusters for fixed $j$; it matches column-major vectorization $t = (j - 1)g + i$.
  For row-major vectorization, the two blocks of $H$ are $e_g^\top \otimes I_n$ and
  $I_g \otimes z^\top$.
- **Lean counterexample**: `Papers.arxiv_2411_07257.erratum_kronecker_rowMajor_mismatch`
  (`g = 2`, `n = 2`, `U = [[1, 1], [0, 0]]`): `U` satisfies all column-sum constraints
  `∑_i U_{ij} = 1`, yet `(I_2 ⊗ e_2ᵀ) *ᵥ vecRowFin U = (2, 0) ≠ (1, 1)`.
- **Formalized statement**: `Papers.arxiv_2411_07257.membershipSumBlock_eq_kronecker`,
  `Papers.arxiv_2411_07257.capacityWeightBlock_eq_kronecker`, and
  `Papers.arxiv_2411_07257.constraintMat_mulVec_vecRow_eq_rhsVec_iff` (`ConstraintMatrix.lean`).

---

### 3. Scaling factor, singularity, and dimension in Theorem 3.3 (*Reduced Linear System*)

- **Source location (`arXiv:2411.07257v1`)**: Section 3.4.4 (*Solution via Linear Systems*),
  `algebric_fuzzy__5_.tex`, lines 321–333 (Theorem 3.3 and equation (33) at line 329, derived
  from the saddle-point KKT system (32) at line 305).
- **Note**:
  1. Eliminating $v^* = -\tfrac{1}{2} Q^{-1} H^\top \lambda^*$ from the saddle-point system (32)
     ($2 Q v^* + H^\top \lambda^* = 0$, $H v^* = h$, line 305) yields
     $H Q^{-1} H^\top \lambda^* = -2 h$, whereas equation (33) at line 329 writes
     $H Q^{-1} H^\top \lambda^* = h$, omitting the factor $-2$ (even with opposite multiplier
     sign, the right-hand side is $2h$, not $h$).
  2. The matrix $H$ has $g + n$ rows and rank $g + n - 1$, so $H Q^{-1} H^\top$ has size
     $(g + n) \times (g + n)$ and is singular (kernel spanned by $(-z, e_g)$), rather than size
     $(g + n - 1) \times (g + n - 1)$ as stated at line 332.
  3. Theorem 3.3 (line 322) describes the system size as *"$(g + n - 1)$, independent of $n$"*,
     whereas $g + n - 1$ depends linearly on $n$. Eliminating one redundant capacity row gives
     an invertible positive-definite $(g + n - 1) \times (g + n - 1)$ system
     $\tilde{H} Q^{-1} \tilde{H}^\top \tilde{\lambda}^* = -2 \tilde{h}$, and further eliminating
     the diagonal data-point block $D_1$ via its Schur complement yields a positive-definite
     $(g - 1) \times (g - 1)$ system whose size is genuinely independent of $n$.
- **Lean counterexample**: `Papers.arxiv_2411_07257.erratum_reduced_system_missing_neg_two`
  (`g = 2`, `n = 2`, `x = (0, 0)`, `c = (1, -1)`, `z = (1, 1)`, `μ = (1, 1)`): every solution
  `lam` of `H Q⁻¹ Hᵀ lam = h` gives `H v = -(1/2) h ≠ h` under `v = -(1/2) Q⁻¹ Hᵀ lam` (and
  `+(1/2) h ≠ h` under `+(1/2) Q⁻¹ Hᵀ lam`), and `H Q⁻¹ Hᵀ` is singular (`¬ IsUnit`).
- **Amended theorems**: `Papers.arxiv_2411_07257.posDef_reducedNormalMat`,
  `Papers.arxiv_2411_07257.reducedKKT_mulVec_iff`,
  `Papers.arxiv_2411_07257.simplifiedMinimizer_eq_reducedNormal`,
  `Papers.arxiv_2411_07257.posDef_clusterSchurMat`, and
  `Papers.arxiv_2411_07257.schurSimplifiedSol_isUniqueMin` (`ReducedSystem.lean`).

---

### 4. Box-infeasibility and non-monotonicity of literal Algorithm 1 (Theorem 4.1)

- **Source location (`arXiv:2411.07257v1`)**: Section 3.5.2, Algorithm 1
  (`algebric_fuzzy__5_.tex`, lines 353–373), and Section 4.1, Theorem 4.1
  (*Monotonic Decrease*, lines 381–406).
- **Note**: Whenever $d_{ij}^{(k)} > 0$ for all $i, j$, Algorithm 1 solves the
  box-unconstrained simplified problem (27)–(29) without checking whether the resulting
  memberships lie in $[0, 1]$, and switches to the box-constrained problem (17)–(20)
  only when some $d_{ij}^{(k)} = 0$. (Algorithm 1 also allows general $m > 1$ in the centroid
  update while invoking $m = 2$ membership subproblems.) Even with $m = 2$, positive integer
  weights and capacities, distinct initial centroids, and unique minimizers at every step,
  iteration `0` can take the simplified branch and produce an infeasible $U^{(1)}$ with
  negative entries whose updated centroid $c^{(1)}$ coincides with a data point, forcing
  iteration `1` into the box-constrained branch where the objective strictly increases:
  $J(U^{(2)}, C^{(2)}) > J(U^{(1)}, C^{(1)})$.
- **Lean counterexample**: `Papers.arxiv_2411_07257.erratum_algorithm1_infeasible_and_nonmonotone`
  (`g = 2`, `n = 3`, `d = 2`, `m = 2`, `x = ((-1, 0), (0, 0), (1, 0))`, `z = (2, 20, 2)`,
  `μ = (23, 1)`, `c⁽⁰⁾ = ((0, 1), (0, -1))`): the unique simplified minimizer `U⁽¹⁾` has
  `U⁽¹⁾_{1,1} = -9/202 < 0` and `c⁽¹⁾ = ((0, 0), (0, 0))` (so `d_{0,1}⁽¹⁾ = 0`), the unique
  box-constrained minimizer `U⁽²⁾` yields `c⁽²⁾ = c⁽¹⁾`, and
  `J(U⁽¹⁾, c⁽¹⁾) = 40925 / 40804 < 5 / 4 = J(U⁽²⁾, c⁽²⁾)`.
- **Formalized statement**: Solve the box-constrained QP at every iteration (accepting the fast
  Schur-complement simplified minimizer precisely when it satisfies `0 ≤ u_{ij} ≤ 1`, justified
  by `isMinOn_feasibleSet_of_isMinOn_simplifiedFeasibleSet`) with consistent fuzzifier `m = 2`.
  Monotonic decrease is proved in `Papers.arxiv_2411_07257.fuzzyObj_succ_le` and
  `Papers.arxiv_2411_07257.antitone_fuzzyObj_repairedAM` (and for consistent general `m` in
  `Papers.arxiv_2411_07257.fuzzyObj_general_step_le`) (`Convergence.lean`).

---

### 5. Infeasible limit points of literal Algorithm 1 (Theorem 4.2)

- **Source location (`arXiv:2411.07257v1`)**: Section 4.2, Theorem 4.2 (*Convergence*,
  `algebric_fuzzy__5_.tex`, lines 410–418).
- **Note**: Because literal Algorithm 1 solves the box-unconstrained simplified problem
  whenever $d_{ij}^{(k)} > 0$, it can remain in the simplified branch for every $k \ge 0$ and
  converge to a limit point $(U^*, C^*)$ violating $0 \le u_{ij}^* \le 1$, which is neither
  feasible nor a stationary point of the original constrained problem (8)–(11).
- **Lean counterexample**: `Papers.arxiv_2411_07257.erratum_algorithm1_infeasible_limit_point`
  (`g = 2`, `n = 2`, `d = 1`, `m = 2`, `x = (0, 1)`, `z = (113, 296)`, `μ = (35, 374)`,
  `c* = (1/5, 1/17)`, `U* = [[-1, 1/2], [2, 1/2]]`): all distances are strictly positive,
  `(U*, c*)` is an exact fixed point of literal Algorithm 1 (hence the constant sequence
  converges to `(U*, c*)`), yet `U*_{0,0} = -1 < 0`, so `U* ∉ feasibleSet z μ` and
  `¬ IsJointStationary x z μ U* c*`.
- **Formalized statement**: For the repaired box-consistent alternating minimization (`m = 2`),
  compactness of `feasibleSet z μ ×ˢ centroidHullSet x g` guarantees that limit points exist
  (`Papers.arxiv_2411_07257.exists_tendsto_subseq_repairedAM`,
  `Papers.arxiv_2411_07257.exists_mapClusterPt_repairedAM`), and every limit point is a joint
  KKT stationary point of the full problem
  (`Papers.arxiv_2411_07257.isJointStationary_of_tendsto_subseq_repairedAM`,
  `Papers.arxiv_2411_07257.isJointStationary_of_mapClusterPt_repairedAM`,
  `Papers.arxiv_2411_07257.exists_limit_point_isJointStationary`) (`Convergence.lean`).

## Source & Attribution

- **Title**: *Advanced Algebraic Manipulation Techniques in Quadratic Programming for Fuzzy Clustering with Generalized Capacity Constraints*
- **Author(s)**: Roger Macedo
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2411.07257 (`arXiv:2411.07257v1`); arXiv math.GM (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

This formalization covers every mathematical definition, lemma, and theorem in Sections 1–4 of
`arXiv:2411.07257v1` (`algebric_fuzzy__5_.tex`), proved under
standard Lean axioms with zero `sorry`s and zero external axioms:

- **Carriers**: Data points and centroids are represented in `EuclideanSpace ℝ (Fin d)`,
  membership and distance matrices in `Matrix (Fin g) (Fin n) ℝ`, quadratic programs via
  `Optimization.qpObj` / `Optimization.IsQPPrimalOpt` / `Optimization.IsQPKKT`
  (`PaperLib.Optimization.NonlinearProgramming.QuadraticProgram`), and saddle-point /
  Schur-complement linear systems via `Matrix.isUnit_kktMatrix`, `Matrix.kkt_mulVec_iff`,
  `Matrix.weightedMinNormSol` (`PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm`),
  and `Matrix.HasFullRowRank` / `Matrix.PosDef.posDef_schurComplement1`
  (`PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix`).
- **Omitted non-theorem content**: Section 5 presents illustrative numerical plots (synthetic
  data) and an empirical comparison table on the UCI Wine dataset rather than mathematical
  theorems, and is outside the scope of this formalization.
- **Repaired source discrepancies**: Five discrepancies in `arXiv:2411.07257v1` (in the proof of
  Lemma 2.1, the Kronecker block ordering of `H`, the scaling and dimension/singularity of the
  reduced system in Theorem 3.3, and the box-infeasibility of literal Algorithm 1 affecting
  Theorems 4.1 and 4.2) are documented in `## Formalization Notes` with compiling rational counterexamples in
  `Errata.lean` and proved in sharp amended form across `ConstraintMatrix.lean`,
  `ReducedSystem.lean`, and `Convergence.lean`.

## Section-to-Module Mapping

| Source Section (`arXiv:2411.07257v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1.1, 2.1–2.3 (Defs. 2.1–2.4, eq. (5), Lemma 2.1), Sec. 3.1 (centroid update) | `Papers/arxiv_2411_07257/Defs.lean` | `distMat`, `fuzzyObj`, `quadObj`, `IsFeasible`, `feasibleSet`, `sum_capacities_eq_sum_weights_of_isSimplifiedFeasible`, `feasibleSet_nonempty`, `centroidUpdate`, `isMinOn_centroidUpdate`, `eq_centroidUpdate_of_isMin`, `centroidUpdate_mem_convexHull` |
| Sec. 3.2–3.3 (Lemmas 3.1–3.2, Theorem 3.1 KKT) | `Papers/arxiv_2411_07257/FullQP.lean` | `convexOn_quadObj`, `isCompact_feasibleSet`, `exists_isMinOn_quadObj_feasibleSet`, `strictConvexOn_quadObj`, `existsUnique_isMinOn_quadObj_feasibleSet`, `isMinOn_quadObj_feasibleSet_iff_exists_isFullQPKKT`, `isJointStationary_iff_blockMin` |
| Sec. 3.4.1–3.4.3 (vectorization, `H`, Lemma 3.3, Theorem 3.2) | `Papers/arxiv_2411_07257/ConstraintMatrix.lean` | `vecRow`, `vecRowFin`, `constraintMat`, `membershipSumBlock_eq_kronecker`, `capacityWeightBlock_eq_kronecker`, `rank_constraintMat`, `finrank_ker_constraintMat`, `hasFullRowRank_reducedConstraintMat`, `existsUnique_isMinOn_quadObj_simplifiedFeasibleSet`, `isMinOn_quadObj_simplifiedFeasibleSet_iff_exists_multipliers` |
| Sec. 3.4.4, 3.5.1 (KKT block system, Theorem 3.3, Lemma 3.4, Schur reduction) | `Papers/arxiv_2411_07257/ReducedSystem.lean` | `kktBlockMat`, `reducedNormalMat`, `posDef_reducedNormalMat`, `reducedKKT_mulVec_iff`, `simplifiedMinimizer_eq_reducedNormal`, `normalMat_eq_fromBlocks`, `clusterSchurMat`, `posDef_clusterSchurMat`, `schurSimplifiedSol_isUniqueMin` |
| Sec. 3.5.2, 4.1–4.2 (Algorithm 1, Theorems 4.1–4.2) | `Papers/arxiv_2411_07257/Convergence.lean` | `isMinOn_feasibleSet_of_isMinOn_simplifiedFeasibleSet`, `IsLiteralAlg1Step`, `IsRepairedAMSeq`, `exists_isRepairedAMSeq`, `fuzzyObj_succ_le`, `antitone_fuzzyObj_repairedAM`, `tendsto_fuzzyObj_repairedAM`, `exists_tendsto_subseq_repairedAM`, `isJointStationary_of_tendsto_subseq_repairedAM`, `isJointStationary_of_mapClusterPt_repairedAM` |
| Formalization notes counterexamples & non-vacuity checks | `Papers/arxiv_2411_07257/Errata.lean` | `erratum_lemma2_1_proof_identity`, `erratum_kronecker_rowMajor_mismatch`, `erratum_reduced_system_missing_neg_two`, `erratum_algorithm1_infeasible_and_nonmonotone`, `erratum_algorithm1_infeasible_limit_point`, `intended_domain_nonvacuity_witness`, `schur_sol_box_feasible_benchmark` |

## Building

```bash
lake build
```
