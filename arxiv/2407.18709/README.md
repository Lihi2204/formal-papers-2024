# Immunity to Increasing Condition Numbers of Linear Superiorization versus Linear Programming

Formalization in Lean 4 of the mathematical theory from *Immunity to Increasing Condition Numbers of Linear Superiorization versus Linear Programming* (`arXiv:2407.18709v3`).

## Formalization Notes

Formalized source: Jan Schröder, Yair Censor, Philipp Süss, and Karl-Heinz Küfer, *Immunity to Increasing Condition Numbers of Linear Superiorization versus Linear Programming*, `arXiv:2407.18709v3` (`https://arxiv.org/abs/2407.18709v3`, revised June 19, 2026; arXiv metadata date 2026-07-09).

### 1. Statement Discrepancy in Section 2.2, Equation (3) (`Immunity_to_Increasing_Condition_Numbers_of_Linear_Superiorization_versus_Linear_Programming.tex`, Section 2.2, Equation (3))

#### Source Statement
In Section 2.2 (*Condition numbers*), Equation (3) writes for a general matrix $A \in \mathbb{R}^{m \times n}$:
$$\kappa_{\mathrm{rel}} = \lim_{h \to 0} \frac{\|A(x + h v - x)\|}{h} \frac{\|x\|}{\|A x\|} = \|A\| \frac{\|x\|}{\|A x\|} \le \|A\| \|A^{-1}\|,$$
where the immediately following sentence and Equation (4) specify that $A^{-1}$ denotes the inverse or, if $A$ is non-square, the Moore–Penrose pseudoinverse $A^+$, defining $\kappa(A) = \|A\|_2 \|A^+\|_2 = \sigma_{\max} / \sigma_{\min}$.

#### Note
The inequality $\|A\|_2 \frac{\|x\|_2}{\|A x\|_2} \le \|A\|_2 \|A^+\|_2$ holds for all $x$ with $A x \neq 0$ when $A$ is square nonsingular or has full column rank ($\ker A = \{0\}$), because $\|x\|_2 = \|A^+ A x\|_2 \le \|A^+\|_2 \|A x\|_2$. However, for a general rectangular matrix $A \in \mathbb{R}^{m \times n}$ with $A \neq 0$ and $\ker A \neq \{0\}$ (in particular whenever $0 < m < n$ and $A \neq 0$, which covers all test matrices in Sections 3.1 and 4), the inequality fails whenever $x$ has a sufficiently large component in $\ker A$: writing $x = x_{\perp} + v$ with $x_{\perp} \in (\ker A)^\perp$, $A x_{\perp} \neq 0$, and $v \in \ker A \setminus \{0\}$, adding scalar multiples of $v$ keeps $A(x_{\perp} + t v) = A x_{\perp}$ fixed while increasing $\|x_{\perp} + t v\|_2$ without bound, so $\kappa_{\mathrm{rel}}(A, x)$ is unbounded above on $\{x \in \mathbb{R}^n : A x \neq 0\}$.

#### Formalized Counterexamples (`Papers/arxiv_2407_18709/Conditioning.lean`)
- `Papers.arxiv_2407_18709.exists_matrixRelCondNumber_gt_of_ker_ne_bot`: For every $A \in \mathbb{R}^{m \times n}$ with $A \neq 0$ and $\ker A \neq \{0\}$, there exists $x \in \mathbb{R}^n$ with $A x \neq 0$ such that $\kappa_2^+(A) < \kappa_{\mathrm{rel}}(A, x)$.
- `Papers.arxiv_2407_18709.exists_matrixRelCondNumber_gt_of_lt`: For every $0 < m < n$ and $A \in \mathbb{R}^{m \times n}$ with $A \neq 0$, there exists $x \in \mathbb{R}^n$ with $A x \neq 0$ such that $\kappa_2^+(A) < \kappa_{\mathrm{rel}}(A, x)$.
- `Papers.arxiv_2407_18709.counterexample_eq3_fin_one_two`: For $A = \begin{pmatrix} 1 & 0 \end{pmatrix} \in \mathbb{R}^{1 \times 2}$ and $x = (1, 2)^\top$, we have $\kappa_2^+(A) = 1$, $A x = 1 \neq 0$, and $\kappa_{\mathrm{rel}}(A, x) = \sqrt{5} > 1$.
- `Papers.arxiv_2407_18709.counterexample_eq3_fin_two_three`: For the full-row-rank matrix $A = \begin{pmatrix} 1 & 0 & 0 \\ 0 & 1 & 0 \end{pmatrix} \in \mathbb{R}^{2 \times 3}$ and $x = (1, 0, 2)^\top$, we have $\mathrm{rank}(A) = 2$, $\kappa_2^+(A) = 1$, $A x = (1, 0)^\top \neq 0$, and $\kappa_{\mathrm{rel}}(A, x) = \sqrt{5} > 1$.

#### Sharp Amended Statements (`Papers/arxiv_2407_18709/Conditioning.lean`)
- **Orthogonal-kernel restriction** (`Papers.arxiv_2407_18709.realMatrixRelCondNumber_le_of_mem_orthogonal_ker`, `Papers.arxiv_2407_18709.matrixRelCondNumber_le_of_mem_orthogonal_ker`): If $x \in (\ker A)^\perp$ and $A x \neq 0$, then
  $$\kappa_{\mathrm{rel}}(A, x) = \|A\|_2 \frac{\|x\|_2}{\|A x\|_2} \le \|A\|_2 \|A^+\|_2 = \kappa_2^+(A).$$
- **Full-column-rank and nonsingular cases** (`Papers.arxiv_2407_18709.matrixRelCondNumber_le_of_injective`, `Papers.arxiv_2407_18709.matrixRelCondNumber_le_of_isUnit`): When $\ker A = \{0\}$ (injective linear map, or square nonsingular matrix $A$), the bound holds for all $x \neq 0$.
- **General rectangular bound** (`Papers.arxiv_2407_18709.matrixRelCondNumber_ker_orthogonal_ratio_bound`): For arbitrary $x \in \mathbb{R}^n$ with $A x \neq 0$, letting $x_{\perp} = x - P_{\ker A} x$ denote the orthogonal projection of $x$ onto $(\ker A)^\perp$, we have $x_{\perp} \neq 0$ and
  $$\|A\|_2 \frac{\|x\|_2}{\|A x\|_2} \le \kappa_2^+(A) \frac{\|x\|_2}{\|x_{\perp}\|_2}.$$

## Source & Attribution

- **Title**: *Immunity to Increasing Condition Numbers of Linear Superiorization versus Linear Programming*
- **Author(s)**: Jan Schröder, Yair Censor, Philipp Süss, Karl-Heinz Küfer
- **Copyright**: Copyright © 2024 Jan Schröder, Yair Censor, Philipp Süss, Karl-Heinz Küfer (retained under CC BY 4.0; `arXiv:2407.18709v3`, revised June 19, 2026; arXiv metadata date 2026-07-09).
- **Source**: https://arxiv.org/abs/2407.18709v3 (`arXiv:2407.18709v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Formalization Boundaries

- **Axiomatic basis**: All definitions, theorems, and witnesses are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only, with zero `sorry`s and no additional axioms.
- **Formalized mathematical content**:
  - **Section 2.2 (Condition numbers, Equations (1)–(4))**: Pointwise relative condition numbers for maps between normed spaces and real matrix-vector multiplication (`relCondNumber`, `matrixRelCondNumber`), Moore–Penrose pseudoinverse spectral condition number (`matrixCondNumber`), sharp upper bounds on $(\ker A)^\perp$ and full-column-rank/nonsingular matrices, orthogonal-projection amplification bound, and unbounded kernel-amplification counterexamples for rectangular matrices with nontrivial kernel.
  - **Section 3.1 (Problem formulation, Equations (5)–(8))**: Box-constrained linear programs (`BoxLinearProgram`) with convexity, closedness, boundedness, compactness, and Weierstrass optimality attainment; inverse-harmonic singular value generator (`invHarmonicSingularValue`, `paperSingularValues`); reverse-SVD matrix family $A_\kappa = U \Sigma_\kappa V$ (`reverseSVDMatrix`, `paperMatrix`) with exact rank, spectral norm, pseudoinverse norm, and condition number $\kappa_2^+(A_\kappa) = \kappa$; and canonical feasible problem (`canonicalLinearProgram`).
  - **Section 3.2 (The superiorization algorithm, Equations (9)–(10) & Algorithm 1)**: Agmon–Motzkin–Schönberg (AMS) half-space projection step (`amsStep`), full cyclic sweep (`amsSweep`) and left-fold composition equivalence, coordinate box clamping (`boxClamp`), restarted exponential step-size schedule (`SuperiorizationSchedule`, `paperSchedule`, `stepSize`), normalized negative-gradient perturbations (`negGradDir`), imperative loop state machine (`AlgorithmState`) and exact iterate correspondence, uniform iterate boundedness relative to $r$-interior points, finite-time sweep termination, strong convergence to a feasible point when $r > 0$, and finite-time satisfaction of absolute and relative stopping tolerances.
  - **Section 4 (Theoretical structure and condition-number immunity)**: Semi-orthogonality of $A_1$ ($A_1 A_1^\top = \frac{1}{100} I_m$ for $m \le n$, $A_1^\top A_1 = \frac{1}{100} I_n$ for $n \le m$), full row linear independence of $A_\kappa$ for $2 \le m \le n$ and $\kappa \ge 1$, row-norm spectral bound $\|A_{i,\cdot}\|_2 \le \|A\|_2$, $r$-interiority of $\mathbb{1}$ whenever $r \kappa \le 10$ (in particular across the entire range $1 \le \kappa \le 10^4$ for $r = 10^{-3}$), uniform $\kappa$-independent iterate bound $\|x^k - \mathbb{1}\|_2 \le 20000$, condition-number-independent strong convergence and finite-time stopping (`conditionImmunity_paperMatrix`), $\kappa$-independent per-iteration scalar operation count `sweepScalarOps`, and an end-to-end concrete $2 \times 3$ witness at $\kappa = 1000$.
- **Unformalized empirical content & formalization note**:
  - Sections 3.3 and 4 of `arXiv:2407.18709v3` also describe software comparisons against Python (`scipy.optimize.linprog` simplex, revised simplex, and interior-point) and Gurobi primal simplex implementations and report runtime/objective plots on randomly generated instances of sizes $80 \times 100$ through $4000 \times 5000$; those numerical experiments are empirical benchmarks rather than mathematical theorems and are not formalized.
  - Section 2.2, Equation (3) states $\|A\| \frac{\|x\|}{\|Ax\|} \le \|A\|\|A^{-1}\|$ for general rectangular $A \in \mathbb{R}^{m \times n}$ without restricting $x$ to $(\ker A)^\perp$; see `## Formalization Notes` for the counterexamples and sharp amended inequalities.

## Module Organization

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| [Conditioning.lean](Papers/arxiv_2407_18709/Conditioning.lean) | Section 2.2, Eqs. (1)–(4) | `relCondNumber`, `matrixRelCondNumber`, `matrixCondNumber`, `matrixRelCondNumber_le_of_mem_orthogonal_ker`, `matrixRelCondNumber_ker_orthogonal_ratio_bound`, `exists_matrixRelCondNumber_gt_of_ker_ne_bot`, `counterexample_eq3_fin_one_two`, `counterexample_eq3_fin_two_three` |
| [ProblemSetup.lean](Papers/arxiv_2407_18709/ProblemSetup.lean) | Section 3.1, Eqs. (5)–(8); Section 4 | `BoxLinearProgram`, `BoxLinearProgram.exists_isOptimal_of_nonempty`, `invHarmonicSingularValue`, `paperSingularValues`, `reverseSVDMatrix`, `paperMatrix`, `paperMatrix_spec`, `paperMatrix_one_mul_transpose`, `paperMatrix_one_transpose_mul`, `canonicalLinearProgram`, `canonicalProblem_witness_fin_two_three` |
| [LinearSuperiorization.lean](Papers/arxiv_2407_18709/LinearSuperiorization.lean) | Section 3.2, Eqs. (9)–(10), Algorithm 1 | `amsStep`, `amsSweep`, `amsSweep_eq_foldl`, `boxClamp`, `boxClamp_apply_eq_min_max`, `SuperiorizationSchedule`, `paperSchedule`, `stepSize`, `AlgorithmState`, `algorithmState_iterate_eq`, `linearSuperiorizationSeq`, `eventually_amsSweep_eq_self`, `exists_tendsto_linearSuperiorizationSeq`, `linearSuperiorization_fin_two_witness` |
| [ConditionImmunity.lean](Papers/arxiv_2407_18709/ConditionImmunity.lean) | Sections 2.2, 3.1, 3.2, 4 | `row_norm_le_l2_opNorm`, `onesVec_rInterior_paperLinearProgram`, `paperMatrix_one_row_inner`, `linearIndependent_rows_paperMatrix`, `canonicalSuperiorizationSeq_paperMatrix_convergent`, `conditionImmunity_paperMatrix`, `sweepScalarOps`, `conditionImmunity_fin_two_three_witness` |
| [../arxiv_2407_18709.lean](Papers/arxiv_2407_18709/) | Public umbrella | Re-exports all four formalization modules under `Papers.arxiv_2407_18709` |
