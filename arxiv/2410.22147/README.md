# Exact Decomposition Branching exploiting Lattice Structures (`arXiv:2410.22147v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, module system) of Sections 1–4 of Katrin Halbig, Timm Oertel, and Dieter Weninger, *"Exact Decomposition Branching exploiting Lattice Structures"* (`arXiv:2410.22147v1`, October 2024).

All definitions, intermediate lemmas, theorems, corollaries, examples, and algorithm exactness/termination proofs in Sections 1–4 are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. One minor statement discrepancy in Remark 3.3 (Section 3.1, `section_misl.tex:125-135`) over `ℝ^{m × n}` without the `max{1, ·}` floor is documented in [Formalization Notes](#formalization-notes), proved false as literally stated by a concrete counterexample, and sharply repaired both over `ℝ^{m × n}` (with `max{1, ·}`) and for non-singular integer submatrices (without `max{1, ·}`), with all downstream Remark 3.3 results proved. Sections 5–6 of the preprint contain C++ / exact SCIP 10.0 / SoPlex 7.0 empirical benchmarks on 90 random MISL and 90 random CFL instances and qualitative conclusions / future directions (no formal mathematical theorems or lemmas).

## Formalization Notes

Formalization notes for Katrin Halbig, Timm Oertel, and Dieter Weninger, *"Exact Decomposition Branching exploiting Lattice Structures"* (`arXiv:2410.22147v1`, October 2024).

### 1. Remark 3.3 (Section 3.1, `section_misl.tex:125-135`, `arXiv:2410.22147v1`)

- **Statement discrepancy**: Remark 3.3 states that for a non-square real matrix $A \in \mathbb{R}^{m \times n}$ with $n < m$ (after transposing if necessary) and any $w \times w$ submatrix $R$ of $A$,
  $$|\det(R)| \le \left(\max_{i=1,\ldots,w} \|a_i\|_2\right)^n.$$
  Unlike the related Hadamard bound in Eq. (5) of Lemma 3.2(ii) (`section_misl.tex:90`), Remark 3.3 omits the floor $\max\{1, \cdot\}$ inside the base when $A$ has real entries of norm strictly less than $1$. If $w \le n$ and $0 < \|a_i\|_2 < 1$ for all rows, raising the maximum norm to the larger exponent $n$ makes the right-hand side strictly smaller than for exponent $w$, allowing $|\det(R)| > (\max_i \|a_i\|_2)^n$.
- **Counterexample (`Papers.arxiv_2410_22147.remark3_3_real_counterexample` in [`DeltaRegularBounds.lean`](Papers/arxiv_2410_22147/DeltaRegularBounds.lean))**: Taking `remark33CounterexampleMatrix` in $\mathbb{R}^{3 \times 2}$ ($n = 2 < m = 3$),
  $$A = \begin{pmatrix} 1/2 & 0 \\ 0 & 1/2 \\ 0 & 0 \end{pmatrix},$$
  and the non-singular $1 \times 1$ submatrix $R = (1/2)$ ($w = 1 \le n$), every row has Euclidean norm at most $1/2$ (both over selected rows and over all rows), whereas $|\det(R)| = 1/2 > 1/4 = (1/2)^2$. Proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Sharp repairs (both proved in [`DeltaRegularBounds.lean`](Papers/arxiv_2410_22147/DeltaRegularBounds.lean) under standard Lean axioms)**:
  1. **Over $\mathbb{R}^{m \times n}$**: `Papers.arxiv_2410_22147.remark3_3_real_submatrix_det_bound` inserts $\max\{1, \cdot\}$, proving for every $A \in \mathbb{R}^{m \times n}$, $w \le n$, row map $r : \mathrm{Fin}\,w \to m$, and injective column map $c : \mathrm{Fin}\,w \to n$ that
     $$|\det(A_{r,c})| \le \left(\max\bigl\{1,\ \max_{i=1,\ldots,w} \|a_{r(i)}\|_2\bigr\}\right)^n.$$
  2. **Over $\mathbb{Z}^{m \times n}$ (non-singular submatrices)**: `Papers.arxiv_2410_22147.remark3_3_int_nonsingular_submatrix_det_bound` shows that for any integer matrix $A \in \mathbb{Z}^{m \times n}$ and any non-singular $w \times w$ submatrix $R$ ($0 < w$, $w \le n$, $\det(R) \neq 0$), at least one entry in the first selected row of $R$ is a nonzero integer, hence $\max_{i=1,\ldots,w} \|a_{r(i)}\|_2 \ge 1$ automatically and the original inequality $|\det(R)| \le (\max_{i=1,\ldots,w} \|a_{r(i)}\|_2)^n$ holds without inserting $\max\{1, \cdot\}$.
- **Downstream preservation**: Using `maxRowNormGeOne` ($\max_i \max\{1, \|a_i\|_2\}$), `Papers.arxiv_2410_22147.remark3_3_submatrix_det_bound`, `Papers.arxiv_2410_22147.isDeltaRegular_nonsquareUpperBound`, `Papers.arxiv_2410_22147.minDeltaRegular_le_nonsquareUpperBound`, and the concrete $6 \times 2$ witness `Papers.arxiv_2410_22147.matrixA5_nonsquareUpperBound` ($\mathrm{nonsquareUpperBound}(A_5) = \mathrm{lcm}\{1,2,3,4\} = 12$) are all verified in full.

### 2. Corollary 3.7 (Section 3.2, `section_misl.tex:327-329`, `arXiv:2410.22147v1`)

- **Non-degeneracy guard (`0 < η`)**: Corollary 3.7 (`misl_isMinimalDeltaRegular`, `MISLProblem.toMixedIntegerProblem_A_isMinimalDeltaRegular` in [`LotSizing.lean`](Papers/arxiv_2410_22147/LotSizing.lean) and `cfl_isMinimalDeltaRegular`, `CFLProblem.toMixedIntegerProblem_A_isMinimalDeltaRegular` in [`FacilityLocation.lean`](Papers/arxiv_2410_22147/FacilityLocation.lean)) explicitly includes `hη : 0 < η`, matching the paper's index convention $[\eta] = \{1, \dots, \eta\}$ with at least one time period or potential facility (at $\eta = 0$, the constraint matrix has empty row or column index and is vacuously $1$-regular regardless of $a$).

## Source & Attribution

- **Title**: *Exact Decomposition Branching exploiting Lattice Structures*
- **Authors / Creators**: Katrin Halbig, Timm Oertel, Dieter Weninger
- **Copyright**: Copyright © 2024 Katrin Halbig, Timm Oertel, Dieter Weninger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.22147 (`arXiv:2410.22147v1`, `arXiv math.OC`, October 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (legal text: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work and this adaptation are provided without warranties of any kind, per Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization ([`Papers/arxiv_2410_22147/`](Papers/arxiv_2410_22147/) and the reusable library module [`../../PaperLib/Optimization/IntegerProgramming/DeltaRegularity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/IntegerProgramming/DeltaRegularity.lean)) and documentation (`README.md`, `## Formalization Notes`) are an AI-generated adaptation translating and verifying the preprint's mathematical content in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Source Coverage (`arXiv:2410.22147v1`) | Main Contents |
| :--- | :--- | :--- |
| [`DeltaRegularity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/IntegerProgramming/DeltaRegularity.lean) | Paper-independent theory (`§§2–3`) | `Matrix.IsDeltaRegular`, `Matrix.IsMinimalDeltaRegular`, `Matrix.minDeltaRegular`, closure operations, TU equivalence (`Δ = 1`), `Pi.scaledIntPoints`, extreme-point lattice containment, split-cut rounding, entrywise LCM lower bound, Hadamard upper bound |
| [`Defs.lean`](Papers/arxiv_2410_22147/Defs.lean) | `§§1–2` (`section_introduction.tex`, `section_roundingrules.tex`) | `MixedIntegerProblem` `(eq:MIP)`, `nonnegPolyhedron` `P(A, b)`, `basisLattice`, `basisSumLattice`, `dualLattice`, Appa–Kotnyek vertex-integrality equivalence (`appa_kotnyek_extremePoints_integral_iff_isDeltaRegular`), split-cut rounding `(Ineq:LatticeApproach1)`–`(Ineq:LatticeApproach2)`, Figure 1 (`fig:example-rounding`) |
| [`DeltaRegularBounds.lean`](Papers/arxiv_2410_22147/DeltaRegularBounds.lean) | `§3.1` (`section_misl.tex:13-150`) | `IsTotallyDeltaModular`, `IsAbcModular`, `HasDuplicativeRelation`, `matrixA1`–`matrixA5`, `halfOneMatrix`, brute-force `lcm` formula (`bruteForceMinDelta`), Lemma 3.1 (`lcmNonzeroNatAbs_le_minDeltaRegular`), Lemma 3.2 (`subdetLcm`, `hadamardUpperBound`), Remark 3.3 counterexample & sharp repairs (`nonsquareUpperBound`) |
| [`LotSizing.lean`](Papers/arxiv_2410_22147/LotSizing.lean) | `§3.2` (`section_misl.tex:152-282, 327-329`) | Algebraic scaling/zero-row lemmas, `(eq:CLS)` & Theorem 3.4 (`cls_isDeltaRegular_one`), `(eq:MISL)` & Theorem 3.5 (`misl_isDeltaRegular`), Corollary 3.7 (MISL minimality), non-vacuous instances `clsInstance`, `mislInstance` |
| [`FacilityLocation.lean`](Papers/arxiv_2410_22147/FacilityLocation.lean) | `§3.2` (`section_misl.tex:285-330`) | `(eq:CFL)` & Theorem 3.6 (`cfl_isDeltaRegular`), single-sourcing column-submatrix extension (`cflSingleSource_isDeltaRegular`), Corollary 3.7 (CFL minimality), non-vacuous instance `cflInstance` |
| [`DecompositionBranching.lean`](Papers/arxiv_2410_22147/DecompositionBranching.lean) | `§§4.1–4.2` (`section_decbranching.tex:1-112, 285-371`) | `DecomposedMIP` `(eq:DB:orig)`, `reformFeasibleSet` `(eq:DB:reform)`, `subproblemFeasibleSet` `(eq:DB:subproblem)`, initial & `ε` disjunctions, Lemma 4.2 (`exists_isOptimal_mem_scaledIntPoints`), Lemma 4.3 (`scaledIntPoints_pair_dotProduct_ge_iff`, `scaledIntPoints_pair_dotProduct_gt_iff`), rounded cuts `(eq:branchingrule:DB)`, `(eq:branchingrule:DB:obj)` |
| [`EpsilonCounterexample.lean`](Papers/arxiv_2410_22147/EpsilonCounterexample.lean) | `§§4.1–4.2` (`section_decbranching.tex:114-282, 373-383`) | Two-block MIP `epsExampleMIP` `(eq:example:epsilon)`, Figure 2 vertices, exact MIP optimum `(1/3, 2/3, 1, 0)`, `t`-step `ε`-trajectory, Remark 4.1 (`remark:DB:epsilon`), minimal `3`-regularity & 1-step rounded resolution |
| [`BranchingTree.lean`](Papers/arxiv_2410_22147/BranchingTree.lean) | `§4.3` (`section_decbranching.tex:386-440`) | Assumption 4.4 (`IsBoundedLPRelaxation`), `DeltaDBNode`, `nodeLPSet`/`nodeMIPSet`, Steps 1–3 of Theorem 4.5 (scaled-grid preservation, `DeltaDBNode.rank`, pruning soundness) |
| [`ExactnessTermination.lean`](Papers/arxiv_2410_22147/ExactnessTermination.lean) | `§4.3` (`section_decbranching.tex:386-451`) | `DeltaDBNodeAction`, `runDeltaDBNode`, `runDeltaDB`, Theorem 4.5 (`deltaDB_terminates_exact`), `deltaDB_eq_none_iff_infeasible` |
| [`EpsilonExecution.lean`](Papers/arxiv_2410_22147/EpsilonExecution.lean) | `§§4.2–4.3` (`section_decbranching.tex:373-383, 407-445`) | `isBoundedLPRelaxation_epsExampleMIP`, `epsExampleStep`, concrete 1-step execution `runDeltaDB_epsExampleMIP` |

## Scope Notes & Non-Formalized Sections

- **Section 3.1 (Remark 3.3)**: Formalized with a real-matrix counterexample and sharp repairs in [`DeltaRegularBounds.lean`](Papers/arxiv_2410_22147/DeltaRegularBounds.lean); see [Formalization Notes](#formalization-notes).
- **Section 5 (`section_results.tex`, `graphics/{misl,cfl}_plot.tex`)**: Reports C++ / exact SCIP 10.0 / SoPlex 7.0 empirical runtimes and node counts on 90 random MISL and 90 random CFL instances (`1h` time limit). Contains no mathematical theorems or lemmas.
- **Section 6 (`section_conclusion.tex`)**: Qualitative summary and prospective directions (Benders decomposition and projected Chvátal–Gomory cuts). Contains no formal mathematical claims.
