# A Bilevel Optimization Based Algorithm for Solving a Class of Price Equilibrium Models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nguyen Ngoc Hai, Le Dung Muu, and Nguyen Van Quy, *A bilevel
optimization based algorithm for solving a class of price equilibrium models*, `arXiv:2412.18114`
(`arXiv math.OC`, December 2024).

## Formalization Notes

Two statements in Section 2 of Nguyen Ngoc Hai, Le Dung Muu, and Nguyen Van Quy, *A bilevel
optimization based algorithm for solving a class of price equilibrium models*, `arXiv:2412.18114`
(`main.tex`), require minor precision adjustments as written in the
compiled source. Both items are documented below together with compiling Lean counterexamples and
their sharp amended formulations.

### 1. Missing $\lambda(1 - \lambda)$ Factor in Strong Convexity (`Section 2`, `main.tex:110`)

- **Source location**: `main.tex`, Section 2, line 110.
- **Note**: The compiled source defines $f$ to be $\gamma$-strongly convex ($\gamma > 0$) on a convex set $C$ by requiring
  $$f(\lambda x + (1 - \lambda)y) \leq \lambda f(x) + (1 - \lambda)f(y) - \gamma \|x - y\|^2 \quad \forall x, y \in C$$
  (with $\lambda \in [0, 1]$ from the preceding convexity display at line 107), omitting the factor $\lambda(1 - \lambda)$ multiplying $\gamma \|x - y\|^2$. Whenever $\lambda = 0$ or $\lambda = 1$ and $x \neq y$ in $C$, the left-hand side equals $\lambda f(x) + (1 - \lambda)f(y)$ whereas the right-hand side is strictly smaller by $\gamma \|x - y\|^2 > 0$, so no function $f : \mathbb{R}^n \to \mathbb{R}$ can satisfy the unscaled inequality on any set containing at least two distinct points.
- **Lean counterexample**: `Papers.arxiv_2412_18114.erratum_unscaled_strong_convex_false` in `Papers/arxiv_2412_18114/Preliminaries.lean` proves that for every $f : \mathbb{R} \to \mathbb{R}$ and every $\gamma > 0$, the unscaled inequality fails on $C = \mathbb{R}$.
- **Formalized statement**: Strong convexity with modulus $\gamma > 0$ on $C$ is formalized via Mathlib's `StrongConvexOn`,
  $$f(a x + b y) \leq a f(x) + b f(y) - \frac{\gamma}{2} a b \|x - y\|^2 \quad \forall x, y \in C,\ \forall a, b \geq 0,\ a + b = 1,$$
  which recovers the standard strong-monotonicity and quadratic lower-bound inequalities used in Sections 3–5.

### 2. Lipschitz Hypothesis on $\varphi$ Instead of $\nabla \varphi$ in Lemma 2.3 (`Section 2`, `Lemma 2.3`, `main.tex:163`)

- **Source location**: `main.tex`, Section 2, Lemma 2.3, line 163.
- **Note**: The compiled statement of Lemma 2.3 assumes that $\varphi$ is a $\beta$-strongly convex differentiable function that is "$L$-Lipschitz on $C$", rather than assuming that its gradient $\nabla \varphi$ is $L$-Lipschitz on $C$. On an unbounded convex domain such as $C = \mathbb{R}^n$ (the domain on which Lemma 2.3 is applied in Theorem 4.1 at lines 281 and 323, and in Section 5 for the quadratic upper-level objective $f(p) = \frac{1}{2} p^T A p + b^T p + c$), a strongly convex differentiable function grows quadratically and cannot be globally Lipschitz continuous, whereas its gradient $\nabla \varphi$ is globally Lipschitz continuous.
- **Lean counterexample**: `Papers.arxiv_2412_18114.erratum_quadratic_not_lipschitz` in `Papers/arxiv_2412_18114/Preliminaries.lean` proves that the strongly convex differentiable function $\varphi(x) = x^2$ (modulus $\beta = 2$) on $\mathbb{R}$ fails to be $L$-Lipschitz on $\mathbb{R}$ for every $L > 0$, even though its derivative $\varphi'(x) = 2x$ is globally $2$-Lipschitz.
- **Formalized statement**: `Papers.arxiv_2412_18114.norm_sub_inv_smul_grad_sq_le` and `Papers.arxiv_2412_18114.norm_sub_smul_grad_sq_le` in `Papers/arxiv_2412_18114/Preliminaries.lean` state Lemma 2.3 under the hypothesis that $\nabla \varphi$ is $L$-Lipschitz on $C$:
  $$\|\nabla \varphi(x) - \nabla \varphi(y)\| \leq L \|x - y\| \quad \forall x, y \in C.$$

## Source & Attribution

- **Title**: *A bilevel optimization based algorithm for solving a class of price equilibrium models*
- **Author(s)**: Nguyen Ngoc Hai, Le Dung Muu, Nguyen Van Quy
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2412.18114 (`arXiv:2412.18114v1`); arXiv math.OC (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Axioms**: Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero `megatheorem` pillars.
- **Compiled source coverage**: Covers every formalizable mathematical definition, lemma, proposition, theorem, and remark in the compiled body of `main.tex` (Sections 2–5, lines 1–785 before `\end{document}`):
  - **Section 2 (Preliminaries)**: Convex subdifferentials, first-order characterizations of convexity and strong convexity, subset cocoercivity (inverse-strong monotonicity) and cocoercivity of operator differences, Xu's recursive sequence lemma (`Lemma 2.1`), demiclosedness of `I - T` for nonexpansive maps (`Lemma 2.2`), and gradient-step contraction bounds (`Lemma 2.3`).
  - **Section 3 (Equilibrium Model)**: Parametric convex supply (`Eq. (3.1)`) and demand (`Eqs. (3.2)–(3.4)`) optimization programs, equivalence between multivalued variational inequalities `MVI(P, F)` and complementarity problems `MCP(P, F)` over closed convex cones, and logarithmic reformulation of budget-constrained demand (`Eqs. (3.3)–(3.4)`).
  - **Section 4 (Equilibrium Operator & Fixed-Point Reduction — `Lemma 4.1`)**: Unique single-valuedness under strong convexity, cocoercivity of supply `S`, negated demand `-D`, and excess supply `F = S - D`, and the fixed-point characterization `p* ∈ Fix(P_P ∘ (I - λ F))` (`Lemma 4.1`, formalized in `EquilibriumModel.lean`).
  - **Section 4 (Bilevel Regularization Algorithm — `Theorem 4.1`)**: Bilevel optimization problem (`BOP`) over `Fix(T)`, existence and uniqueness of the strongly convex upper-level solution, variational optimality condition, finite-termination characterization (`Theorem 4.1 (i)`), and global strong convergence (`Theorem 4.1 (ii)`) via boundedness, asymptotic regularity, cluster-point extraction, and Xu's lemma.
  - **Section 4 (Explicit Projections — `Remark 4.1`)**: Explicit termination characterization and closed-form projection formulas on `ℝ^n_+` and box sets (`Remark 4.1`).
  - **Section 5 (Numerical Model Verification)**: Formalizes the Section 5 quadratic-linear objective functions, polyhedral constraint set, step-size schedule `λ_k = α_k = 1 / (k + 2)^{1/2}`, and a concrete intended-domain witness (`section5_joint_nonvacuity`) satisfying every hypothesis of the Section 3–4 theorems simultaneously. Section 5's empirical runtime/iteration tables (`Tables 1–2`) are computational experiment reports rather than mathematical theorems and are not formalized.

## Module & Section Map

| Source Section | Lean Module | Key Declarations (`Papers.arxiv_2412_18114`) |
|:--- |:--- |:--- |
| Entrypoint | `Papers/arxiv_2412_18114.lean` | Re-exports all four modules below |
| Section 2 | `Papers/arxiv_2412_18114/Preliminaries.lean` | `subdifferential`, `IsCocoerciveOn`, `IsCocoerciveOn.sub`, `xu_sequence_tendsto_zero`, `demiclosed_sub_of_nonexpansive`, `norm_sub_inv_smul_grad_sq_le`, `norm_sub_smul_grad_sq_le` |
| Section 3 & Lemma 4.1 | `Papers/arxiv_2412_18114/EquilibriumModel.lean` | `supplySet`, `demandSet`, `excessSupplySet`, `IsMVISol`, `IsMCPSol`, `isMVISol_iff_isMCPSol_of_isConvexCone`, `budgetDemandSet_eq_logDemandSet`, `supplyMap_isCocoerciveOn`, `neg_demandMap_isCocoerciveOn`, `excessSupplyMap_isCocoerciveOn`, `mem_fixedPoints_projectedForwardOperator_iff` |
| Section 4 | `Papers/arxiv_2412_18114/BilevelAlgorithm.lean` | `IsBOPSol`, `existsUnique_isBOPSol`, `IsValidStepSequences`, `bilevelIterates`, `theorem_4_1_termination`, `theorem_4_1_convergence`, `remark_4_1_termination_iff`, `remark_4_1_proj_nonnegOrthant`, `remark_4_1_proj_box` |
| Section 5 | `Papers/arxiv_2412_18114/NumericalModel.lean` | `quadForm`, `upperObj`, `linearUtility`, `polyhedralStrategySet`, `sqrtStepSeq`, `isValidStepSequences_sqrtStepSeq`, `section5_joint_nonvacuity` |
| Section 2 formalization notes | `## Formalization Notes` | Counterexamples and adjusted formulations for two compiled source statements |
