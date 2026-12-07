# Stochastic Variance Reduced Gradient Method for Linear Ill-Posed Inverse Problems (`arXiv:2403.12460v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Qinian Jin and Liuhong Chen, *"Stochastic variance reduced gradient method
for linear ill-posed inverse problems"* (`arXiv:2403.12460v1`, *Inverse Problems*, DOI:
`https://doi.org/10.1088/1361-6420/add04b`).

All formalized definitions, lemmas, propositions, theorems, Fredholm integral models, and source
formalization notes counterexamples live inside `namespace Papers.arxiv_2403_12460` and are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Mathematical Scope & Module Map

The paper studies a two-step-size stochastic variance reduced gradient (SVRG) method for solving
finite-sum linear ill-posed inverse problems $A_i x = y_i$ ($i = 1, \dots, N$) between general
(possibly infinite-dimensional and non-separable) real Hilbert spaces $X$ and $Y_i$, stacked as
$A x = y$ in the $\ell^2$-product space `PiLp 2 Y` with noisy right-hand side $\|y^\delta - y\| \le \delta$.

| Module | Paper Section(s) | Main Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2403_12460/Defs.lean` | Sections 1 & 3 (eqs. (1.1), (1.6), (3.1)) | Stacked operator `piLp2 A`, component norm parameters `maxSqOpNorm` and `maxOpNorm`, variational theory and existence/uniqueness of $x_0$-minimal norm solutions (`IsMinimalNormSolution`, `existsUnique_isMinimalNormSolution`, `isMinimalNormSolution_of_sourceCondition`). |
| `Papers/arxiv_2403_12460/Filtration.lean` | Section 1 (p. 4 filtrations) | Canonical uniform product sample space `SamplePath N` and probability measure `sampleMeasure N`, finite coordinate dependency `DependsOnFinset`, inner-step and epoch filtrations `stepFiltration` and `epochFiltration`, and exact conditional expectation identities (`DependsOnFinset.condExp_stepFiltration_coord`). |
| `Papers/arxiv_2403_12460/Algorithms.lean` | Sections 1, 3, 5 (eqs. (1.3)–(1.4), Algorithms 1–4) | Landweber iteration (`landweberIter`), SGD (`sgdIter`), baseline single-step-size SVRG (`svrg0Outer`, `svrg0Inner`), two-step-size SVRG (`svrgOuter`, `svrgInner`), dual-variable SVRG (`svrgDualOuter`, `svrgDualInner`, primal-dual equivalence), discrepancy-principle SVRG (`svrgDPOuter`, `svrgDPInner`), unbiasedness, and variance-reduced second-moment bounds. |
| `Papers/arxiv_2403_12460/Stability.lean` | Section 2 (Lemma 2.1, Remark 2.1) | Qualitative continuity with respect to noisy data (`continuous_svrgOuter_data`, `tendsto_expect_norm_svrgOuter_sub_sq`), quantitative mean-square stability $\mathbb{E}[\|x_n^\delta - x_n\|^2] \le C_0 n \delta^2$ (`svrgStabilityConst`, `condExp_norm_svrgOuter_sub_sq_succ_le`, `expect_norm_svrgOuter_sub_sq_le`), and canonical admissible step-size schedules (`svrgStepSizeOuter`, `svrgStepSizeInner`, `svrgStepSize_spec`, `svrgStepSize_one_spec`). |
| `Papers/arxiv_2403_12460/PrimalDual.lean` | Section 3 (Lemmas 3.1 & 3.2) | Epoch-conditional and full-expectation primal residual decrease (`condExp_norm_svrgOuter_sub_sol_sq_succ_le`, `expect_norm_svrgOuter_sub_sol_sq_succ_le`, `expect_norm_svrgOuter_sub_sol_sq_antitone`) and dual iterate decrease (`condExp_norm_svrgDualOuter_sub_sq_succ_le`, `expect_norm_svrgDualOuter_sub_sq_succ_le`) under $x^\dagger - x_0 = A^* \lambda^\dagger$. |
| `Papers/arxiv_2403_12460/ExactRate.lean` | Section 3 (Lemma 3.3, Theorem 3.4) | Primal-dual coupling parameter `svrgRateEta`, $O((n + 1)^{-1})$ exact-data mean-square rate (`expect_norm_svrgOuter_sub_sq_le_div_succ`), seven-parameter rate constant `svrgRateConst`, and $O(\delta)$ noisy-data rates (`expect_norm_svrgOuter_noisy_sub_sq_le`, `expect_norm_svrgOuter_floor_inv_sub_sq_le`, `eventually_expect_norm_svrgOuter_sub_sq_le_of_tendsto_mul`, `eventually_expect_norm_svrgOuter_sub_sq_le_of_isTheta`, `isBigO_expect_norm_svrgOuter_sub_sq_of_isTheta`). |
| `Papers/arxiv_2403_12460/Convergence.lean` | Section 4 (Lemmas 4.1–4.2, Theorems 4.3–4.4) | Perturbed source-condition rates (`exists_lamdag_expect_norm_svrgOuter_sub_sq_le_div_succ`, `exists_const_expect_norm_svrgOuter_sub_sq_le_div_succ`), non-expansive initial-guess perturbation stability (`condExp_norm_svrgOuter_init_sub_sq_succ_le`, `expect_norm_svrgOuter_init_sub_sq_le`), and source-free exact-data and noisy-data mean-square convergence (`tendsto_expect_norm_svrgOuter_sub_sq_atTop`, `tendsto_expect_norm_svrgOuter_noisy_sub_sq`). |
| `Papers/arxiv_2403_12460/DiscrepancyPrinciple.lean` | Section 5 (Proposition 5.1) | Discrepancy decrease constant `svrgDPConst`, step-size existence (`exists_svrgDPConst_pos`), pathwise stopping index `svrgDPStopIndex`, epoch decrease (`condExp_norm_svrgDPOuter_sub_sq_succ_le`, `expect_norm_svrgDPOuter_sub_sq_succ_le`), residual-sum bound (`sum_expect_svrgDPFlag_norm_sub_sq_le`), and almost-sure finite termination (`measure_forall_gt_svrgDPOuter_eq_zero`, `ae_exists_norm_svrgDPOuter_sub_le`, `ae_svrgDPStopIndex_spec`). |
| `Papers/arxiv_2403_12460/FredholmModels.lean` | Section 6 (eqs. `(6.1)`–`(6.2)`, Examples 6.1–6.3) | Infinite-dimensional $L^2([a, b])$ Fredholm integral collocation operators (`FredholmL2`, `not_finiteDimensional_fredholmL2`, `fredholmSampleNode`, `fredholmRowOp`, `fredholmRowOp_apply_eq_integral`, `fredholmRelativeNoisyData`), the three benchmark test problems (`phillipsOp`, `gravityOp`, `gravityDefaultOp`, `shawOp`), and joint infinite-dimensional $L^2([0, 1])$ instantiations (`gravityDefaultOp_sourceCondition_rate`, `gravityDefaultOp_sourceFree_convergence`, `gravityDefaultOp_discrepancy_termination`). |
| `Papers/arxiv_2403_12460/Counterexamples.lean` | `## Formalization Notes` (§1–§4) | Constructive Hilbert-space counterexamples refuting the printed discrepancies recorded in `## Formalization Notes`. |

### Scope Boundary for Section 6 Empirical Benchmarks

Section 6 combines mathematical definitions of the Fredholm integral collocation
system `(6.1)` and Examples 6.1–6.3 (`phillips`, `gravity`, `shaw`) — all formalized in
`FredholmModels.lean` on $L^2([a, b])$ — with empirical MATLAB R2022a Monte Carlo simulation tables
(Tables 1–3) and reconstruction/boxplot figures (Figures 1–2) over 100 random runs; those empirical
runtime tables and simulation plots are outside formal theorem scope.

See `## Formalization Notes` for details of the four source discrepancies and repairs.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled source of Qinian Jin and
Liuhong Chen, *"Stochastic variance reduced gradient method for linear ill-posed inverse problems"*
(`arXiv:2403.12460v1`, `main.tex`), together with compiling
counterexamples in `Papers/arxiv_2403_12460/Counterexamples.lean` and the corresponding repairs in
`namespace Papers.arxiv_2403_12460`.

---

### 1. Component Operator-Norm Parameter $L = \max_i \|A_i\|^2$ vs. Printed $\max_i \|A_i\|$

- **Source location**: `arXiv:2403.12460v1`, Section 1, equation (1.6) (`main.tex` line 279), used
  in the step-size conditions and variance bounds in Section 2 (Lemma 2.1, equation (2.1),
  Remark 2.1, equation (2.3), lines 298–442), Section 3 (Lemmas 3.1–3.3 and Theorem 3.4,
  lines 453–734), Section 4 (Lemmas 4.1–4.2 and Theorems 4.3–4.4, lines 754–918), and Section 5
  (Proposition 5.1, lines 967–1003).
- **Note**: Equation (1.6) defines
  $$L := \max\bigl\{\|A_i\| : i = 1, \dots, N\bigr\}$$
  without squaring $\|A_i\|$, whereas every variance estimate in the proofs (lines 384–392, 495–503,
  818–828, and 985–990) bounds $\|A_i^* z\|^2 \le \|A_i\|^2 \|z\|^2 \le L \|z\|^2$ and requires
  $L$ to scale quadratically with $A_i$. Under the literal printed formula
  $L_{\mathrm{lit}} = \max_i \|A_i\|$, take $X = Y_i = \mathbb{R}$, $N = 40$, $m = 1$,
  $A_0 = 20\,\mathrm{id}_{\mathbb{R}}$, $A_i = 0$ for $i \ne 0$, $y = 0$, $x^\dagger = 0$,
  $x_0 = 1$, $\hat{x}_0 = 0$, $\gamma_0 = 1 / 800$, and $\gamma_1 = 1 / 25$. Then
  $L_{\mathrm{lit}} = 20$, $\|A\|^2 = 400$, $1 - \gamma_1 L_{\mathrm{lit}} = 1 / 5 > 0$,
  $2 \gamma_0 - \gamma_0^2 \|A\|^2 - 2 m \gamma_1^2 L_{\mathrm{lit}} / N = 11 / 40000 > 0$,
  $x^\dagger = 0$ is the unique $x_0$-minimal norm solution of $A x = 0$, and the benchmark source
  condition $x^\dagger - x_0 = A^* \lambda^\dagger$ holds with $\lambda^\dagger = (-1/20) e_0$, yet
  $$\mathbb{E}[\|x_n - x^\dagger\|^2] = \left(\frac{33}{20}\right)^n \xrightarrow{n \to \infty} \infty.$$
- **Counterexamples in `Counterexamples.lean`**:
  - `Papers.arxiv_2403_12460.expect_norm_svrgOuter_maxOpNorm_counterexample_eq`
  - `Papers.arxiv_2403_12460.not_expect_norm_svrgOuter_init_sub_sq_le_of_maxOpNorm`
  - `Papers.arxiv_2403_12460.not_tendsto_expect_norm_svrgOuter_sub_sq_of_maxOpNorm`
- **Formalization**: `Papers/arxiv_2403_12460/Defs.lean` defines both `maxOpNorm` ($\max_i \|A_i\|$) and
  `maxSqOpNorm` ($\max_i \|A_i\|^2$), and all stability, rate, convergence, and
  discrepancy-principle theorems use `maxSqOpNorm A`.

---

### 2. Epoch Filtration $\mathcal{F}_n = \mathcal{F}_{n, 0}$ vs. Printed $\mathcal{F}_{n-1, m-1}$

- **Source location**: `arXiv:2403.12460v1`, Section 1 (`main.tex` line 267), used in
  conditional expectations at epoch $n$ in Section 2 (lines 406–417), Section 3 (Lemma 3.1,
  lines 458–462, and Lemma 3.2, lines 555–560), Section 4
  (Lemma 4.2, lines 831–844), and Section 5 (lines 985–1002).
- **Note**: Line 267 defines $\mathcal{F}_{n, k}$ as the $\sigma$-algebra
  generated by the random indices strictly prior to inner step $(n, k)$ and sets
  $\mathcal{F}_n := \mathcal{F}_{n-1, m-1}$ for $n \ge 1$. Besides leaving $\mathcal{F}_0$
  unspecified, $\mathcal{F}_{n-1, m-1}$ omits the final inner-loop random index $i_{n-1, m-1}$ of
  epoch $n - 1$ on which $x_n = x_{n-1, m}$ depends. Even when $\max_i \|A_i\|^2 = \max_i \|A_i\| = 1$,
  take $X = Y_i = \mathbb{R}$, $N = 2$, $m = 1$, $A_0 = \mathrm{id}_{\mathbb{R}}$, $A_1 = 0$,
  $y = 0$, $x^\dagger = 0$, $x_0 = 1$, $\gamma_0 = 3 / 4$, and $\gamma_1 = 1 / 2$. At $n = 1$,
  $\mathcal{F}_{0, 0}$ is the trivial $\sigma$-algebra $\perp$: $x_1$ is not
  $\mathcal{F}_{0, 0}$-measurable, and on the event $\{\omega \mid \omega(0, 0) = 1\}$ of measure
  $1 / 2$ we have $x_1(\omega) = 0$, so the left-hand side of equation (3.2) in
  Lemma 3.1 evaluates to $81 / 16384 > 0$ while the right-hand side is nonpositive.
- **Counterexamples in `Counterexamples.lean`**:
  - `Papers.arxiv_2403_12460.not_stronglyMeasurable_svrgOuter_stepFiltration_pred`
  - `Papers.arxiv_2403_12460.not_condExp_svrgOuter_sub_sol_sq_le_stepFiltration_pred`
- **Formalization**: `Papers/arxiv_2403_12460/Filtration.lean` defines
  `epochFiltration N m n := stepFiltration N m n 0` ($\mathcal{F}_{n, 0}$, generated by
  $\{(n', k') \mid n' < n,\; k' < m\}$ with $\mathcal{F}_0 = \perp$), under which all
  epoch-conditional inequalities hold almost everywhere.

---

### 3. Exponent of $\gamma_1$ in the Data-Stability Constant $C_0$

- **Source location**: `arXiv:2403.12460v1`, Section 2, Lemma 2.1 (`main.tex` line 303 vs. proof on line 426).
- **Note**: The statement of Lemma 2.1 on line 303 prints
  $$C_0^{\mathrm{printed}} :=
    \frac{\gamma_0^2}{2 \gamma_0 - \gamma_0^2 \|A\|^2 - 2 m \gamma_1^2 L / N} +
    \frac{m \gamma_1^2}{2 N (1 - \gamma_1 L)},$$
  with $\gamma_1^2$ in the numerator of the second summand, whereas the proof on line 426 obtains
  $\frac{m \gamma_1}{2 N (1 - \gamma_1 L)} \delta^2$ via Young's inequality. Take $X = Y_0 = \mathbb{R}$,
  $N = 1$, $m = 3$, $A_0 = \mathrm{id}_{\mathbb{R}}$ (so $\max_i \|A_i\|^2 = \max_i \|A_i\| = \|A\|^2 = 1$),
  $\gamma_0 = \gamma_1 = 1 / 6$, $x_0 = 0$, $y = 0$, $y^\delta = e_0$, $\delta = 1$, and $n = 1$.
  All step-size and noise-bound hypotheses hold, yet
  $$\mathbb{E}[\|x_1^\delta - x_1\|^2] = \frac{450241}{1679616} > \frac{1}{4} =
    C_0^{\mathrm{printed}} \cdot 1 \cdot 1^2.$$
  In addition, in the proof of Theorem 3.4 (lines 724–731), substituting
  Lemma 2.1 and Lemma 3.3 into $\mathbb{E}[\|x_n^\delta - x^\dagger\|^2] \le
  2 \mathbb{E}[\|x_n^\delta - x_n\|^2] + 2 \mathbb{E}[\|x_n - x^\dagger\|^2]$ requires retaining
  the factor of $2$ on both summands rather than the unscaled intermediate display on line 730
  (for $N = 1$, $m = 1$, $A_0 = \mathrm{id}_{\mathbb{R}}$, $\gamma_0 = 1 / 2$, $\gamma_1 = 1 / 100$,
  $x_0 = 1$, $x^\dagger = 0$, $\lambda^\dagger = -e_0$, $y = 0$, $y^\delta = 3 e_0$, $\delta = 3$,
  and $n = 1$, $\mathbb{E}[\|x_1^\delta - x^\dagger\|^2] = 40401 / 10000$ exceeds the unscaled
  line-730 right-hand side; this constant factor does not change the $O(\delta)$ conclusion of
  Theorem 3.4).
- **Counterexamples in `Counterexamples.lean`**:
  - `Papers.arxiv_2403_12460.not_expect_norm_svrgOuter_sub_sq_le_printedStabilityConst`
  - `Papers.arxiv_2403_12460.not_expect_norm_svrgOuter_noisy_sub_sq_le_unscaled`
- **Formalization**: `Papers/arxiv_2403_12460/Stability.lean` defines `svrgStabilityConst` with linear
  numerator $(m : \mathbb{R}) * \gamma_1 / (2 * (N : \mathbb{R}) * (1 - \gamma_1 L))$ matching line
  426, and `Papers/arxiv_2403_12460/ExactRate.lean` retains the factor of $2$ in
  `svrgRateConst` and `expect_norm_svrgOuter_noisy_sub_sq_le`.

---

### 4. Left-Endpoint Shift $c +$ in the Fredholm Midpoint Collocation Formula

- **Source location**: `arXiv:2403.12460v1`, Section 6, equation (6.1) (`main.tex` line 1050),
  applied to Example 6.1 (`phillips`, $[c, d] = [-6, 6]$)
  and Example 6.3 (`shaw`, $[c, d] = [-\pi/2, \pi/2]$).
- **Note**: Line 1050 states that equation (6.1) is obtained *"by sampling at
  $s_i \in [c, d]$ with $i = 1, \dots, N$, where the kernel $K(s, t)$ is continuous on
  $[c, d] \times [a, b]$ and $s_i = (i - 0.5)(d - c)/N$ for $i = 1, \dots, N$"*, omitting the left
  endpoint shift $c +$. For any symmetric interval $[c, d] = [-a, a]$ with $a > 0$ and any $N \ge 2$,
  at $i = N$ the printed formula evaluates to
  $$s_N^{\mathrm{printed}} = \frac{(N - 0.5)(2a)}{N} = 2a - \frac{a}{N} \ge \frac{3}{2} a > a,$$
  which lies strictly outside $[-a, a]$ — in particular exiting $[-6, 6]$ in Example 6.1 (`phillips`)
  and $[-\pi/2, \pi/2]$ in Example 6.3 (`shaw`) for every $N \ge 2$.
- **Counterexamples in `Counterexamples.lean`**:
  - `Papers.arxiv_2403_12460.fredholmPrintedNode_notMem_symmetric_Icc`
  - `Papers.arxiv_2403_12460.fredholmPrintedNode_notMem_phillips_Icc`
  - `Papers.arxiv_2403_12460.fredholmPrintedNode_notMem_shaw_Icc`
- **Formalization**: `Papers/arxiv_2403_12460/FredholmModels.lean` defines the affine midpoint collocation
  nodes `fredholmSampleNode c d N i := c + ((i : ℝ) + 1 / 2) * (d - c) / (N : ℝ)` (`0`-indexed
  `i : Fin N`), which agrees with the printed formula when $c = 0$ (Example 6.2 `gravity` on
  $[0, 1]$) and satisfies `fredholmSampleNode c d N i ∈ Set.Icc c d` whenever $c \le d$.

## Source & Attribution

- **Title**: *Stochastic variance reduced gradient method for linear ill-posed inverse problems*
- **Author(s)**: Qinian Jin, Liuhong Chen
- **Copyright**: Copyright © 2024 Qinian Jin, Liuhong Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.12460 (`arXiv:2403.12460v1`); DOI: https://doi.org/10.1088/1361-6420/add04b; *Inverse Problems*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
