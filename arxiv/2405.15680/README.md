# More on Jensen Functional and Convexity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, multi-step refinements, and proofs in **Shoshana Abramovich**, *More on Jensen functional and convexity* (`arXiv:2405.15680v1`).

## Formalization Notes

The following minor statement discrepancies were noted in the compiled LaTeX source (`main.tex`) of Shoshana Abramovich, *More on Jensen functional and convexity* (`arXiv:2405.15680v1`, 2024-05-22). None affects the underlying iterative telescoping method or the main results once the three notations below are clarified.

### 1. Index Set in the Modified-Weight Refinement (Theorem 5)

- **Source location**: `arXiv:2405.15680v1`, Section 1, Theorem 5 (`main.tex`, line 257).
- **Note**: The index set $J$ entering $H_J$, $\mathbf{m}^*$, and $\mathbf{M}^*$ is printed as
  $$J = \{i : \alpha_i - \beta_i \neq 0\}$$
  rather than the residual-weight support
  $$J = \{i : \alpha_i - m \beta_i \neq 0\}, \qquad m = \min_{1 \le i \le n} \left(\frac{\alpha_i}{\beta_i}\right).$$
  In the decomposition of $J_n(f, \mathbf{x}, \alpha) - m J_n(f, \mathbf{x}, \beta)$, each coordinate $i$ carries the residual weight $\alpha_i - m \beta_i \ge 0$. Whenever a coordinate satisfies $\alpha_i = \beta_i$ while $m < 1$, its residual weight $\alpha_i - m \beta_i = (1 - m)\beta_i$ is strictly positive; excluding $i$ from $J$ omits a positive term from the upper bound.
- **Lean witness**: `Papers.arxiv_2405_15680.counterexample_theorem5_unscaledDiffSupport` (`Papers/arxiv_2405_15680/Basic.lean`) exhibits the convex function $f(t) = t^2$ on $C = [0, 6]$ with $n = 3$, $\alpha = (1/6, 1/2, 1/3)$, $\beta = (1/3, 1/3, 1/3)$, and $\mathbf{x} = (0, 0, 6)$, satisfying all standing hypotheses of Theorem 1 with $J = \{i : \alpha_i - \beta_i \neq 0\} = \{1, 2\}$ nonempty ($m = 1/2$), where the literal upper bound evaluates to $16/3 < 8 = J_3(f, \mathbf{x}, \alpha)$.
- **Formalized statement**: `Papers.arxiv_2405_15680.jensenFunctional_bounds_modifiedWeights` (and `jensenFunctional_bounds_modifiedWeights_of_nonneg`) replaces `unscaledDiffSupport α β` with `residualSupport α β` ($J = \{i : \alpha_i - m\beta_i \neq 0\}$), restoring the two-sided inequality.

### 2. Weight Step Index and Step Count in the Fixed-Dimension Maximum-Ratio Recursion (Theorems 3 and 7)

- **Source location**: `arXiv:2405.15680v1`, Section 2, first branch of the recursive weight definition (`main.tex`, lines 371–374) preceding Theorem 7 (`main.tex`, lines 386–407), and Theorem 3 (`main.tex`, lines 198–217).
- **Note**:
  1. For $k = 2, \dots, N$ and $M_{k-1} \neq p_{i, k-1} / q_{i, k-1}$, the weight update is printed with step-$k$ weight $q_{i, k}$ as
     $$p_{i, k} = p_{i, k-1} - M_{k-1} q_{i, k},$$
     whereas the second branch (`main.tex`, line 375) and the constant-$\mathbf{q}$ precursor in Section 1 (`main.tex`, lines 185–188) use the previous-step weight $q_{i, k-1}$. Subtracting $M_{k-1} q_{i, k}$ instead of $M_{k-1} q_{i, k-1}$ breaks the normalization identity $\sum_{i=1}^n p_{i, k} = 1$ whenever $\mathbf{q}_k \neq \mathbf{q}_{k-1}$ and allows $p_{i, k} > 0$ for $i \neq j_1$, falsifying the ratio product formula of Theorem 7 (`main.tex`, line 401).
  2. As in Theorem 9 below, when $N = 0$ the empty sum $\sum_{k=1}^0 M_k J_n(f, \mathbf{x}_k, \mathbf{q}_k)$ vanishes, so $J_n(f, \mathbf{x}_1, \mathbf{p}_1) \le 0$ fails whenever $f$ is strictly convex and $\mathbf{x}_1$ is non-constant; Theorems 3 and 7 therefore carry the routine step-count assumption $1 \le N$ (matching $k = 1, \dots, N$).
- **Lean witness**: `Papers.arxiv_2405_15680.counterexample_theorem7_literal_eq25` (`Papers/arxiv_2405_15680/FixedDimIterates.lean`) exhibits $f(t) = t^2$ on $C = [0, 1]$ with $n = 2$, $N = 2$, $\mathbf{p}_1 = (1/4, 3/4)$, $\mathbf{q}_1 = (1/2, 1/2)$, $\mathbf{q}_2 = (1/100, 99/100)$, $\mathbf{x}_1 = (0, 1)$, and $j_1 = 2$ (0-based index `1`), for which the literal update yields $\sum_{i=1}^2 p_{i, 2} = 347/200 \neq 1$ and $M_2 = 47/2 \neq 150/99 = p_{j_1, 1} / (q_{j_1, 1} q_{j_1, 2})$.
- **Formalized statement**: `Papers.arxiv_2405_15680.maxIterWeights` and `sub_sum_maxIterRatio_mul_jensenFunctional_nonpos_and_eq` (with interval specialization `sub_sum_maxIterRatio_mul_jensenFunctional_nonpos_and_eq_Icc`, and constant-weight Theorem 3 variants `sub_sum_const_maxIterRatio_mul_jensenFunctional_nonpos_and_eq*`) assume $1 \le N$ and use $p_{i, k-1} - M_{k-1} q_{i, k-1}$ for all $i \neq j_1$, restoring $\sum_{i=1}^n p_{i, k} = 1$, $p_{i, k} \le 0$ for $i \neq j_1$, and both conclusions of Theorems 3 and 7.

### 3. Product Denominator Index and Step Count in the Dimension-Reducing Maximum-Ratio Recursion (Theorem 9, Eq. (2.17))

- **Source location**: `arXiv:2405.15680v1`, Section 2, Theorem 9, Eq. (2.17) (`main.tex`, lines 614–624).
- **Note**:
  1. Equation (2.17) (`main.tex`, line 622) prints the ratio product formula as
     $$M_k = \frac{p_{j_1, 1}}{\prod_{m=1}^k q_{j_1, m}}, \qquad k = 1, \dots, N,$$
     using the fixed initial index $j_1$ at every step $m \ge 2$. When $M_1$ is attained at another index $i < j_1$ as well, step 1 eliminates $i$ and compresses the remaining indices, shifting the position of the unique positive weight from $j_1$ to $j_2 < j_1$ (and potentially reducing $n_2 \le j_1$ so $q_{j_1, 2}$ is out of bounds for $\mathbf{q}_2 \in \mathbb{R}^{n_2}$). Even when $j_1 \le n_2$ stays in bounds, $q_{j_1, 2}$ evaluates the wrong coordinate of $\mathbf{q}_2$.
  2. When $N = 0$, the empty sum $\sum_{k=1}^0 M_k J_{n_k}(f, \mathbf{x}_k, \mathbf{q}_k)$ vanishes, so $J_{n_1}(f, \mathbf{x}_1, \mathbf{p}_1) \le 0$ fails whenever $f$ is strictly convex and $\mathbf{x}_1$ is non-constant; Theorem 9 therefore requires $1 \le N$ (matching $k = 1, \dots, N$).
- **Lean witnesses**: `Papers.arxiv_2405_15680.counterexample_theorem9_literal_eq217` (`Papers/arxiv_2405_15680/ReducedMaxIterates.lean`) constructs $f(t) = t^2$ on $C = [0, 1)$ with $n_1 = 3$, $N = 2$, $\mathbf{p}_1 = (2/5, 2/5, 1/5)$, $\mathbf{q}_1 = (3/10, 3/10, 4/10)$, $\mathbf{q}_2 = (1/4, 3/4)$, and $j_1 = 2$ (0-based index `1`), where $j_1 < n_2 = 2$ remains in bounds while $M_2 = 16/3 \neq 16/9 = p_{j_1, 1} / (q_{j_1, 1} q_{j_1, 2})$. Companion `counterexample_theorem9_literal_eq217_out_of_bounds` exhibits $n_1 = 3$ and $j_1 = 3$ (0-based index `2`) with $n_2 = 2 < 3$.
- **Formalized statement**: `Papers.arxiv_2405_15680.reducedMaxRatio_eq_div_prod` and `sub_sum_reducedMaxRatio_mul_jensenFunctional_nonpos_and_eq` (with interval specialization `sub_sum_reducedMaxRatio_mul_jensenFunctional_nonpos_and_eq_Ico`) assume $1 \le N$ and replace $q_{j_1, m}$ by the tracked maximizing index $q_{j_m, m}$ (where $j_2 = j_3 = \dots = j_N$ stabilizes after step 1), while `reducedMax_eq_fixed_of_strict_init` proves that the literal $q_{j_1, m}$ formula holds under the strict initial maximality hypothesis of Remark 1.

## Source & Attribution

- **Title**: *More on Jensen functional and convexity*
- **Author(s)**: Shoshana Abramovich (Department of Mathematics, University of Haifa)
- **Copyright**: Copyright © 2024 Shoshana Abramovich (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2405.15680](https://arxiv.org/abs/2405.15680) (`arXiv:2405.15680v1`, posted 2024-05-22); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2405.15680.lean` and `Papers/arxiv-2405.15680/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, intermediate lemmas, theorems, remarks, and counterexamples are proved in Lean under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture hypotheses:

- **Normalized Jensen functional and single-step comparison bounds (Section 1)**:
  - Normalized Jensen functional $J_n(f, \mathbf{x}, \mathbf{p}) = \sum_{i=1}^n p_i f(x_i) - f(\sum_{i=1}^n p_i x_i)$ on an arbitrary convex subset $C$ of a real vector space, together with linearity, reindexing, telescoping, and nonnegativity/positivity APIs.
  - Dragomir's lower and upper bounds $\min_i (p_i / q_i) J_n(f, \mathbf{x}, \mathbf{q}) \le J_n(f, \mathbf{x}, \mathbf{p}) \le \max_i (p_i / q_i) J_n(f, \mathbf{x}, \mathbf{q})$ (Theorem 1).
  - Sayyari–Dehghanian–Barsam two-sided comparison bounds with respect to summed weights $\beta + \gamma$ and midpoint weights $(\beta + \gamma)/2$ (Theorem 4).
  - Repaired Pham–Doan–Duong modified-weight refinement over the residual-weight support $J = \{i : \alpha_i - m \beta_i \neq 0\}$ where $m = \min_i (\alpha_i / \beta_i)$, paired with a concrete counterexample for the unscaled difference support $\{i : \alpha_i - \beta_i \neq 0\}$ (Theorem 5).
- **Fixed-dimension iterative refinements (Sections 1 and 2)**:
  - Minimum-ratio fixed-dimension recursive weights and points splitting $m_k = \min_i (p_{i,k}/q_{i,k})$ equally across all $s_k$ attaining indices and replacing their points by the $\mathbf{q}_k$-barycenter, yielding the $N$-step variable-weight lower bound (Theorem 6), constant-weight specialization (Theorem 2), and Sababheh's uniform-weight ($q_i = 1/n$) corollary.
  - Repaired maximum-ratio fixed-dimension recursive weights and points anchored at an initial maximizer $j_1$, proving unique persistence of $j_1$ at every step $k \ge 1$, the closed-form product formula $M_k = p_{j_1, 1} / \prod_{m=1}^k q_{j_1, m}$, $N$-step ($1 \le N$) variable-weight and constant-weight upper bounds (Theorems 7 and 3), and a counterexample to the literal step-$k$ weight index $q_{i, k}$ in the first branch of the recursive weight definition.
- **Dimension-reducing iterative refinements and partial-replacement unification (Section 2)**:
  - Support-pruning minimum-ratio recursion eliminating all $s_k$ attaining indices and appending a single consolidated barycenter term of weight $m_k$, proving monotone dimension reduction $n_1 \ge n_2 \ge \dots \ge n_N \ge 1$ and the $N$-step lower bound (Theorem 8).
  - Partial-replacement minimum-ratio recursion replacing the $s_{k-1}$ eliminated minimum-ratio terms by $r_{k-1}$ copies ($1 \le r_{k-1} \le s_{k-1}$) of the barycenter at weight $m_{k-1} / r_{k-1}$, unifying the fixed-dimension ($r_{k-1} = s_{k-1}$) and single-copy ($r_{k-1} = 1$) regimes (Concluding Remarks).
  - Support-pruning maximum-ratio recursion eliminating all ties for $M_k$ except the tracked index $j_k$, proving dimension and index stabilization $n_1 \ge n_2 = n_k = n_N$ for $k \ge 2$, the sharp tracked-index product formula $M_k = p_{j_1, 1} / \prod_{m=1}^k q_{j_m, m}$, $N$-step ($1 \le N$) upper bounds (Theorem 9), the strict initial maximality specialization recovering the fixed-dimension update and unshifted product formula (Remark 1), and counterexamples demonstrating index shifting when $M_1$ has ties below $j_1$.

## Section-to-Module Mapping

| Paper Section (`arXiv:2405.15680v1`) | Lean Module | Key Declarations (`namespace Papers.arxiv_2405_15680`) |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv-2405.15680.lean` | Re-exports all four modules below |
| §1 Introduction: Definition of $J_n$, Theorem 1 (`Th1`), Theorem 4 (`Th4`), Theorem 5 (`Th5`) | `Papers/arxiv-2405.15680/Basic.lean` | `jensenFunctional`, `minRatio`, `maxRatio`, `dragomir_jensen_bounds`, `dragomir_jensen_bounds_of_nonneg`, `jensenFunctional_bounds_add_weights_Icc`, `auxiliaryFunctional`, `residualSupport`, `minModifiedWeight`, `maxModifiedWeight`, `jensenFunctional_bounds_modifiedWeights`, `counterexample_theorem5_unscaledDiffSupport`, `nonvacuity_benchmark_quad_Icc` |
| §1–§2 Fixed-dimension refinements: Theorem 2 (`Th2`, `1.1`), Theorem 3 (`Th3`), Theorem 6 (`Th6`, `2.1`–`2.3`), Theorem 7 (`Th7`, `2.4`–`2.7`) | `Papers/arxiv-2405.15680/FixedDimIterates.lean` | `minAttainingSet`, `minAttainingCount`, `minIterWeights`, `minIterPoints`, `minIterRatio`, `sub_sum_minIterRatio_mul_jensenFunctional_nonneg_Ico`, `sub_sum_const_minIterRatio_mul_jensenFunctional_nonneg_Ico`, `sub_sum_uniform_minIterRatio_mul_jensenFunctional_nonneg`, `maxIterWeights`, `maxIterPoints`, `maxIterRatio`, `maxIterWeights_unique_maximizer`, `maxIterRatio_eq_div_prod`, `sub_sum_maxIterRatio_mul_jensenFunctional_nonpos_and_eq_Icc`, `sub_sum_const_maxIterRatio_mul_jensenFunctional_nonpos_and_eq_Ico`, `counterexample_theorem7_literal_eq25`, `nonvacuity_benchmark_fixedDim_two_step` |
| §2 Dimension-reducing minimum-ratio & partial-replacement refinements: Theorem 8 (`Th8`, `2.8`–`2.13`) & Concluding Remarks ($1 \le r_{k-1} \le s_{k-1}$) | `Papers/arxiv-2405.15680/ReducedDimIterates.lean` | `nonMinSupport`, `reducedMinState`, `reducedMinDim`, `reducedMinWeights`, `reducedMinPoints`, `reducedMinRatio`, `sub_sum_reducedMinRatio_mul_jensenFunctional_nonneg_Icc`, `partialMinState`, `partialMinDim`, `partialMinWeights`, `partialMinPoints`, `partialMinRatio`, `sub_sum_partialMinRatio_mul_jensenFunctional_nonneg`, `partialMinState_eq_reducedMinState_of_one`, `partialMinDim_eq_init_of_max_mult` |
| §2 Dimension-reducing maximum-ratio refinements & stabilization: Theorem 9 (`Th9`, `2.14`–`2.19`) & Remark 1 (`Rem1`) | `Papers/arxiv-2405.15680/ReducedMaxIterates.lean` | `maxKeepSupport`, `nextMaxIndex`, `reducedMaxState`, `reducedMaxDim`, `reducedMaxWeights`, `reducedMaxIndex`, `reducedMaxPoints`, `reducedMaxRatio`, `reducedMaxDim_and_index_eq_one`, `reducedMaxRatio_eq_div_prod`, `sub_sum_reducedMaxRatio_mul_jensenFunctional_nonpos_and_eq_Ico`, `reducedMax_eq_fixed_of_strict_init`, `counterexample_theorem9_literal_eq217`, `counterexample_theorem9_literal_eq217_out_of_bounds`, `nonvacuity_benchmark_reducedDim_Ico` |

See `## Formalization Notes` for three minor statement discrepancies noted during formalization of `arXiv:2405.15680v1`.
