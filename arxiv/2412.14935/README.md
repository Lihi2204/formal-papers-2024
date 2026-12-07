# Effective Method with Compression for Distributed and Federated Cocoercive Variational Inequalities (`arXiv:2412.14935v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Anchored strictly to the compiled text of `arxiv.tex` (`arXiv:2412.14935v1`, lines 161–562). Every item below identifies a mathematical discrepancy in a compiled statement under the paper's standing assumptions, references a compiling Lean counterexample on genuine carriers satisfying all standing assumptions, and points to the proved sharp amended statement.

### 1. Omitted stepsize upper bound in Lemma 2 (`arxiv.tex:391-395`)

- **Compiled statement (`arXiv:2412.14935v1`, `arxiv.tex:391-395`)**: Under Assumptions 1–3, Lemma 2 states that Algorithm 1 satisfies
  $$\mathbb{E}\|F(z^K) - g^K\|^2 \le \frac{\gamma \ell (1 + \alpha/n)}{1 - \gamma \ell (1 + \alpha/n)} \mathbb{E}\|F(z^0)\|^2$$
  without imposing any upper bound on the stepsize $\gamma > 0$.
- **Note**: Steps `456–462` in the proof divide by $1 - \gamma \ell (1 + \alpha/n)$, which requires $\gamma < \frac{1}{\ell (1 + \alpha/n)}$ to remain strictly positive. Whenever $F(z^0) \neq 0$ and $\gamma > \frac{1}{\ell (1 + \alpha/n)}$ (with $\ell > 0, \alpha \ge 0$), the denominator $1 - \gamma \ell (1 + \alpha/n)$ is strictly negative, forcing the right-hand side to be strictly negative while the left-hand side is nonnegative, so the inequality fails. At the boundary $\gamma_0 = \frac{1}{\ell (1 + \alpha/n)}$, the denominator vanishes, and for non-degenerate compressors (such as Rademacher compression with $\alpha > 0$ and $F(z^0) \neq 0$), the left-hand side is strictly positive at $K = 1$.
- **Lean counterexamples**:
  - `Papers.arxiv_2412_14935.erratum1_lemma2_counterexample` (`Errata.lean`): $H = \mathbb{R}$, $n = 1$, $F_0(z) = z$, Rademacher compressor under `fairCoinMeasure` ($\ell = \mu = \alpha = 1$), $z_0 \equiv 1$, $K = 1$, and $\gamma = 1 > \frac{1}{2}$ yields $\mathrm{LHS} = 1 > -2 = \mathrm{RHS}$.
  - `Papers.arxiv_2412_14935.erratum1_lemma2_boundary_counterexample` (`Errata.lean`): same setup at the boundary $\gamma = \frac{1}{2} = \frac{1}{\ell (1 + \alpha/n)}$ gives vanishing denominator $1 - \gamma \ell (1 + \alpha/n) = 0$ and $\mathrm{LHS} = \frac{1}{4} > 0$.
  - `Papers.arxiv_2412_14935.exists_counterexample_lemma_2_of_ge` (`InnerBounds.lean`): on $\mathbb{R}^2$ with $n = 2$, $F_i = \mathrm{id}$, and Rademacher compression ($\alpha = 1$), all assumptions hold while at $K = 1$ the denominator vanishes at the boundary $\gamma_0 = \frac{1}{\ell (1 + \alpha/n)}$ with $\mathrm{LHS} > 0$, and the claimed inequality fails for every strict stepsize $\gamma > \frac{1}{\ell (1 + \alpha/n)}$.
- **Sharp amended statement**: `Papers.arxiv_2412_14935.lemma_2` and `Papers.arxiv_2412_14935.lemma_2_const` (`InnerBounds.lean`) add the explicit hypothesis `hγ_lt : γ < 1 / (ℓ * (1 + α / n))` (alongside `0 < γ`). Theorem 1 chooses $\gamma = \frac{1}{8\ell(1+\alpha/n)} < \frac{1}{\ell(1+\alpha/n)}$, so downstream convergence results are unaffected.

### 2. Bilinear saddle-point cocoercivity constant in Section 6 (`arxiv.tex:541`)

- **Compiled statement (`arXiv:2412.14935v1`, `arxiv.tex:535-542`)**: For the finite-sum bilinear saddle-point problem
  $$g(x, y) = \frac{1}{n} \sum_{i=1}^n \left[ x^\top A_i y + a_i^\top x + b_i^\top y + \frac{\lambda}{2}\|x\|^2 - \frac{\lambda}{2}\|y\|^2 \right], \qquad A = \frac{1}{n}\sum_{i=1}^n A_i,$$
  with $n = 10$, $d = 100$, and $\lambda = 1$, line 541 states that the cocoercivity constant is $\ell = \|A\|_2^2 / \lambda$.
- **Note**: On the product Euclidean space with $\ell^2$ norm $\|(x, y)\|^2 = \|x\|^2 + \|y\|^2$, the saddle-point operator $F(x, y) = (A y + a + \lambda x,\, -A^\top x - b + \lambda y)$ satisfies
  $$\langle F(z_1) - F(z_2), z_1 - z_2 \rangle = \lambda \|z_1 - z_2\|^2, \qquad \|F(z_1) - F(z_2)\|^2 = \lambda^2 \|z_1 - z_2\|^2 + \|A(y_1 - y_2)\|^2 + \|A^\top(x_1 - x_2)\|^2.$$
  Choosing $(x_1, y_1) - (x_2, y_2) = (0, v_0)$ where $\|v_0\| = 1$ attains $\|A v_0\| = \|A\|_2$ gives
  $$\frac{\|F(z_1) - F(z_2)\|^2}{\langle F(z_1) - F(z_2), z_1 - z_2 \rangle} = \frac{\lambda^2 + \|A\|_2^2}{\lambda} = \lambda + \frac{\|A\|_2^2}{\lambda} > \frac{\|A\|_2^2}{\lambda}$$
  for every $n \ge 1$, $d \ge 1$, $\lambda > 0$, and arbitrary matrices $A_i$. In particular, when $A = 0$ (e.g., $A_i = 0$ or cancelling client matrices) and $a_i = b_i = 0$, $\|A\|_2^2 / \lambda = 0$ while $F(z) = \lambda z$ is $\lambda$-cocoercive and fails $0$-cocoercivity. Moreover, for heterogeneous $A_i$, each local operator $F_i$ has cocoercivity modulus $\lambda + \|A_i\|_2^2 / \lambda$.
- **Lean counterexamples**:
  - `Papers.arxiv_2412_14935.erratum2_bilinear_cocoercivity_counterexample` (`Errata.lean`): concrete instance with $n = 10$, $d = 100$, $\lambda = 1$, $A_i = I_{100}$, $a_i = b_i = 0$, showing $F$ is $1$-strongly monotone and $\|A\|_2 = 1$, yet fails `(‖A‖ ^ 2 / 1)`-cocoercivity (`2 ≤ 1` fails at `(0, e₀)` and `0`).
  - `Papers.arxiv_2412_14935.section6_sharpness_for_arbitrary_matrices` (`Errata.lean`): proves failure of $\|F(z_1) - F(z_2)\|^2 \le \ell \langle F(z_1) - F(z_2), z_1 - z_2 \rangle$ for **every** $\ell < \lambda + \|A\|_2^2 / \lambda$ (including $\|A\|_2^2 / \lambda$), failure of `IsCocoercive β F` for every $\beta > (\lambda + \|A\|_2^2 / \lambda)^{-1}$, and failure of `IsCocoercive (1 / ℓ) F` for every $0 < \ell < \lambda + \|A\|_2^2 / \lambda$, for arbitrary matrices $A_i \in \mathbb{R}^{d \times d}$ whenever $n \ge 1$, $d \ge 1$, $\lambda > 0$.
- **Sharp amended statements**:
  - `Papers.arxiv_2412_14935.isCocoercive_finiteSumOp_matrixBilinearSaddleOp` (`Errata.lean`): for all $n \ge 1$ and $\lambda > 0$, the averaged operator $F$ is $\lambda$-strongly monotone and $(\lambda + \|A\|_2^2 / \lambda)$-cocoercive (`IsCocoercive (1 / (λ + ‖A‖ ^ 2 / λ)) F`).
  - `Papers.arxiv_2412_14935.local_cocoercive_matrixBilinearSaddleOp` (`Errata.lean`): each local operator $F_i$ satisfies Assumption 1 for every $\ell \ge \max_i (\lambda + \|A_i\|_2^2 / \lambda)$.

### 3. Bilinear saddle-point Lipschitz smoothness constant in Section 6 (`arxiv.tex:539`)

- **Compiled statement (`arXiv:2412.14935v1`, `arxiv.tex:535-542`)**: For the same finite-sum bilinear saddle-point problem $g(x, y)$ (`arxiv.tex:537`), line 539 states that the problem is $L$-smooth with $L = \|A\|_2$.
- **Note**: For any $z_1, z_2 \in \mathbb{R}^d \times \mathbb{R}^d$, the squared-norm identity holds identically for both the saddle-point operator $F = (\nabla_x g, -\nabla_y g)$ and the full objective gradient $\nabla g = (\nabla_x g, \nabla_y g)$:
  $$\|F(z_1) - F(z_2)\|^2 = \|\nabla g(z_1) - \nabla g(z_2)\|^2 = \lambda^2 \|z_1 - z_2\|^2 + \|A(y_1 - y_2)\|^2 + \|A^\top(x_1 - x_2)\|^2 \le \bigl(\lambda^2 + \|A\|_2^2\bigr) \|z_1 - z_2\|^2,$$
  with equality at $z_1 - z_2 = (0, v_0)$ where $\|v_0\| = 1$ maximizes $\|A v\|$. Consequently, the exact Lipschitz constant of both $F$ and $\nabla g$ is $\sqrt{\lambda^2 + \|A\|_2^2}$, which strictly exceeds $\|A\|_2$ whenever $\lambda \neq 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2412_14935.erratum3_bilinear_lipschitz_counterexample` (`Errata.lean`): with $n = 10$, $d = 100$, $\lambda = 1$, $A_i = I_{100}$, $a_i = b_i = 0$, verifies partial gradients of $g$ and proves both `¬ LipschitzWith ‖A‖ F` and `¬ LipschitzWith ‖A‖ gGrad` (`√2 > 1` at `(0, e₀)` and `0`).
  - `Papers.arxiv_2412_14935.section6_sharpness_for_arbitrary_matrices` (`Errata.lean`): proves neither $F$ nor $\nabla g$ is $L$-Lipschitz for any $L < \sqrt{\lambda^2 + \|A\|_2^2}$ for arbitrary matrices $A_i \in \mathbb{R}^{d \times d}$ whenever $n \ge 1$, $d \ge 1$, $\lambda > 0$.
- **Sharp amended statements**:
  - `Papers.arxiv_2412_14935.hasGradientAt_bilinearFiniteSumObj`, `Papers.arxiv_2412_14935.lipschitzWith_bilinearFiniteSumGrad`, and `Papers.arxiv_2412_14935.lipschitzWith_finiteSumOp_matrixBilinearSaddleOp` (`Errata.lean`): establish the exact full gradient $\nabla g$ and prove `LipschitzWith (Real.toNNReal √(λ ^ 2 + ‖A‖ ^ 2))` for both $\nabla g$ and $F$ when $n \ge 1$.

### Notation Notes (Non-Blocking Proof-Line Typos in `arxiv.tex`)

These minor typographical slips inside intermediate proof displays do not affect theorem statements:
- `arxiv.tex:373` (proof of Lemma 1): writes $\langle z^k - z^{k-1}, F(z^k) - F(z^{k-1}) \rangle \ge \mu \|F(z^k) - F(z^{k-1})\|^2$ instead of $\mu \|z^k - z^{k-1}\|^2$; line 377 uses the correct term $-\frac{2\mu}{3\gamma}\|z^k - z^{k-1}\|^2$.
- `arxiv.tex:361-377`, `arxiv.tex:446-456` (proofs of Lemmas 1 and 2): omit $\mathbb{E}$ around some intermediate squared-norm and inner-product expressions before taking expectations.
- `arxiv.tex:461` (proof of Lemma 2): writes $(1 - \gamma\mu)\mathbb{E}\|g^{k-1}\|^2 - \mathbb{E}\|g^{k-1}\|^2$ in place of $\mathbb{E}\|g^{k-1}\|^2 - \mathbb{E}\|g^k\|^2$, corrected immediately on line 462.

## Source & Attribution

- **Title**: *Effective Method with Compression for Distributed and Federated Cocoercive Variational Inequalities* (Russian original: *«Эффективный метод с компрессией для распределенных и федеративных кокоэрсивных вариационных неравенств»*)
- **Authors**: Daniil Medyakov, Gleb Molodtsov, Aleksandr Beznosikov (Д. О. Медяков, Г. Л. Молодцов, А. Н. Безносиков)
- **Copyright**: Copyright © 2024 Daniil Medyakov, Gleb Molodtsov, Aleksandr Beznosikov (the authors), retained under the source license.
- **Source**: [`https://arxiv.org/abs/2412.14935`](https://arxiv.org/abs/2412.14935) (`arXiv:2412.14935v1`, dated 2024-12-19; no DOI assigned).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/) (legal code: [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Both the source preprint and this adapted formalization are provided as-is without warranties of any kind (see Section 5 of [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are an AI-generated formalization adapted from `arXiv:2412.14935v1`. Mathematical definitions, theorem statements, and proofs have been translated from the compiled Russian LaTeX source into Lean 4, with explicit statement repairs and formalization notes recorded in `## Formalization Notes`. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope & Formalization Overview

This formalization covers all analytical results in Sections 1–5 of `arXiv:2412.14935v1` together with the analytical finite-sum bilinear saddle-point problem in Section 6, formalized in Lean 4 (`v4.36.0`, `module` system) on genuine real Hilbert spaces, Euclidean $\ell^2$ spaces (`EuclideanSpace ℝ (Fin d)` and `WithLp 2`), and canonical infinite product probability measures (`Measure.infinitePi`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

**Explicit scope boundaries and formalization choices:**

- **Empirical experiments outside scope**: Section 6 (`arxiv.tex:543-553`, Figure 1) compares numerical convergence curves for empirical `fp32`-to-`int8` quantization (`Q-MARINA`), `Rand-K`, and uncompressed iterations. Those empirical runs and plots are experimental evaluations and are not formalized beyond the analytical bilinear saddle-point problem (`arxiv.tex:535-542`).
- **Joint strong measurability for random inputs**: On general probability spaces $(\Xi, \mu_{\mathcal{C}})$ and real Hilbert spaces $H$, evaluating $C(\xi, F_i(z^k) - F_i(z^{k-1}))$ at random vectors requires joint strong measurability `StronglyMeasurable (Function.uncurry C)` for Bochner integrability; this hypothesis is discharged unconditionally for both `Optimization.rademacherCompressor` and `Optimization.randKApply`.
- **Integer inner-epoch length**: Theorem 1 and Corollary 1 specify $K = \frac{30\ell(1+\alpha/n)}{\mu}$. Since $K$ indexes discrete loop iterations (`K : ℕ`), `theorem_1` assumes `30 * ℓ * (1 + α / n) / μ ≤ K`, instantiated via `innerStepsChoice ℓ α μ n = ⌈30 * ℓ * (1 + α / n) / μ⌉₊` in `corollary_1_accuracy`, `corollary_1_comm_bound`, `corollary_1_isBigO`, and `remark_1`.
- **Statement discrepancies**: Lemma 2 omits the stepsize condition $\gamma < \frac{1}{\ell(1+\alpha/n)}$, and Section 6 writes $L = \|A\|_2$ and $\ell = \|A\|_2^2/\lambda$ instead of $\sqrt{\lambda^2 + \|A\|_2^2}$ and $\lambda + \|A\|_2^2/\lambda$. All three discrepancies, compiling counterexamples on genuine carriers, and amended theorems are documented in `## Formalization Notes`.

## Source-to-Lean Correspondence

Anchored to `arxiv.tex` (`arXiv:2412.14935v1`):

| Source Item (`arxiv.tex`) | Lean Declaration(s) | Notes |
|:--- |:--- |:--- |
| Eq. (1), Eq. (2) (`L204-206`, `L226-229`) | `Papers.arxiv_2412_14935.finiteSumOp`, `isVariationalInequalitySol_finiteSumOp_iff` | Generalized to arbitrary real inner product / Hilbert spaces `H`. |
| Example 1 (`L208-214`) | `example_minimization_vi_iff`, `example_minimization_vi_euclidean_iff` | Unconstrained convex minimization $\leftrightarrow$ `VI(Set.univ, ∇f)`. |
| Example 2 (`L215-221`) | `example_saddlePoint_vi_iff`, `example_saddlePoint_vi_euclidean_iff` | Convex-concave minimax $\leftrightarrow$ `VI(Set.univ, saddleGradOp gx gy)`. |
| Assumption 1 (`L275-281`) | `finiteSumOp_isCocoercive`, `finiteSumOp_lipschitzWith`, `isCocoercive_inv_iff` | Averaging preserves $\ell$-cocoercivity and $\ell$-Lipschitz continuity. |
| Assumption 2 (`L284-290`) | `IsStronglyMonotoneOperator`, `pos_and_le_of_isStronglyMonotone_finiteSumOp`, `pos_of_isStronglyMonotone_finiteSumOp` | Automatically yields `0 < n`, `0 < ℓ`, and `μ ≤ ℓ` when `0 < μ`. |
| Assumption 3 (`L292-298`) | `Optimization.IsUnbiasedCompressor`, `rademacherCompressor`, `randKApply` | Includes `α = 0` identity; joint measurability proved for concrete compressors. |
| Assumption 4 (`L300-303`) | Explicit `hδ : δ ∈ Set.Ioc 0 1`, `Optimization.randKRatio` | Realizes $\delta = k / d$ for `Rand-K`. |
| Algorithm 1 (`L310-334`) | `marinaStep`, `marinaEpoch`, `marinaOuter`, `marinaEpochMeasure`, `marinaMeasure`, `measurePreserving_epochStepSplit`, `measurePreserving_outerEpochSplit`, `memLp_marinaEpoch`, `memLp_marinaOuter` | Canonical infinite product probability spaces with prefix-splitting measure-preservation and inductive $L^2$ propagation. |
| Lemma 1 (`L336-387`) | `inner_grad_norm_sq_step_le`, `lemma_1_step`, `lemma_1`, `lemma_1_const` | Inner estimator contraction $\mathbb{E}\|g^K\|^2 \le (1 - \frac{2\gamma\mu}{3})^K \mathbb{E}\|F(z^0)\|^2$. |
| Lemma 2 (`L391-469`) | `inner_error_step_le`, `inner_grad_diff_sq_le`, `inner_grad_diff_sq_le_telescoping`, `lemma_2`, `lemma_2_const`, `exists_counterexample_lemma_2_of_ge` | Repaired with $\gamma < \frac{1}{\ell(1+\alpha/n)}$; boundary degeneracy at $\gamma_0 = \frac{1}{\ell(1+\alpha/n)}$ and strict disproof for $\gamma > \frac{1}{\ell(1+\alpha/n)}$. |
| Theorem 1 (`L473-497`) | `epoch_norm_finiteSumOp_sq_le`, `theorem_1`, `theorem_1_of_pos`, `theorem_1_iter` | Outer-epoch contraction by $1/2$ and $(1/2)^S$ geometric convergence. |
| Corollary 1 (`L499-519`) | `workerCommCost`, `outerEpochsForAccuracy`, `innerStepsChoice`, `corollary_1_accuracy`, `corollary_1_comm_bound`, `corollary_1_isBigO` | Explicit non-asymptotic bound and $\mathcal{O}(\cdot)$ scaling as $\varepsilon \to 0^+$. |
| Remark 1 (`L520-525`) | `remark_1`, `remark_1_randK_instantiation`, `remark_1_randK_minimization_witness` | Balanced regime $\alpha = n, \delta \le 1/\alpha$ plus concrete `Rand-K` realization. |
| Section 6 bilinear problem (`L535-542`) | `bilinearFiniteSumObj`, `bilinearFiniteSumGrad`, `bilinearFiniteSumObj_eq_avg`, `finiteSumOp_matrixBilinearSaddleOp_eq_avg`, `hasGradientAt_bilinearFiniteSumObj`, `strongConvexOn_bilinearFiniteSumObj_fst`, `strongConvexOn_neg_bilinearFiniteSumObj_snd`, `isSaddlePointOn_univ_iff_bilinearFiniteSum_eq_zero`, `lipschitzWith_bilinearFiniteSumGrad`, `lipschitzWith_finiteSumOp_matrixBilinearSaddleOp`, `isCocoercive_finiteSumOp_matrixBilinearSaddleOp`, `local_cocoercive_matrixBilinearSaddleOp`, `section6_sharpness_for_arbitrary_matrices`, `section6_marina_bilinear_witness` | Exact finite-sum reduction, strong convexity/concavity, repaired Lipschitz & cocoercivity constants, universal sharpness, and heterogeneous $n = 10, d = 100$ MARINA witness. |

## Module Structure

- [`Setup.lean`](Papers/arxiv_2412_14935/Setup.lean): distributed variational inequality setup, minimization and saddle-point reductions, cocoercive finite-sum properties, Algorithm 1 (`marinaStep`, `marinaEpoch`, `marinaOuter`), canonical product measures (`Measure.infinitePi`), prefix-splitting `MeasurePreserving` lemmas, and $L^2$ propagation (`MemLp 2`).
- [`InnerBounds.lean`](Papers/arxiv_2412_14935/InnerBounds.lean): inner-loop variance decomposition, contraction (`lemma_1`), telescoping estimator-error bound (`lemma_2` with repaired stepsize condition), and universal sharpness counterexample (`exists_counterexample_lemma_2_of_ge`).
- [`Convergence.lean`](Papers/arxiv_2412_14935/Convergence.lean): outer-epoch contraction (`theorem_1`, `theorem_1_iter`), communication cost API, accuracy and complexity bounds (`corollary_1_accuracy`, `corollary_1_comm_bound`, `corollary_1_isBigO`), and balanced variance-compression regime (`remark_1`, `remark_1_randK_instantiation`).
- [`Errata.lean`](Papers/arxiv_2412_14935/Errata.lean): compiling counterexamples for the three source statement discrepancies, repaired Section 6 finite-sum bilinear saddle-point theorems, universal matrix sharpness theorem, and concrete intended-domain MARINA convergence witnesses.

Supporting reusable theory for Hilbert-space cocoercive finite-sum averaging, bilinear saddle-point operators, unbiased stochastic compression, and `Rand-K` coordinate sparsification resides in `PaperLib.Optimization.Compression` (`Cocoercive`, `Unbiased`, `RandK`).

## Verification

```bash
lake build
lake exe runLinter --no-build
```
