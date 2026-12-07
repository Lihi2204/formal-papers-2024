# Higher-Order Tensor Methods for Minimizing Difference of Convex Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Ion Necoara
- **Title**: *Higher-order tensor methods for minimizing difference of convex functions*
- **Source**: `arXiv:2401.05063v1` (`higherorderDC_0.tex`; arXiv math.OC, 2024)
- **Lean module namespace**: `Papers.arxiv_2401_05063` (`Papers/arxiv_2401_05063/`)

## Formalization Notes

The notes below record three minor statement discrepancies observed while formalizing the compiled LaTeX source `higherorderDC_0.tex` (`arXiv:2401.05063v1`) of Ion Necoara, *Higher-order tensor methods for minimizing difference of convex functions*, together with the global smoothness convention in Assumption 3.1 (`Assumption1`) and the Definition 2 constant-level hypothesis in Theorems 5.1–5.2. Each of the three discrepancies has a machine-checked counterexample on genuine Euclidean/real carriers satisfying all standing assumptions of the paper, together with the sharp amended statement formalized in `Papers/arxiv_2401_05063/Errata.lean` and `Papers/arxiv_2401_05063/Theorem4Erratum.lean`.

---

### 1. Iteration Index Range in Theorem 4.2 (Section 4, Theorem 4.2, Eq. (17))

- **Compiled source location (`arXiv:2401_05063v1`)**: `higherorderDC_0.tex`, Section 4, Theorem 4.2, Eq. (17) (line 367).
- **Note**:
  Eq. (17) states the global sublinear rate bound over the index range $i = 0, \dots, k - 1$:
  $$\min_{i = 0 : k - 1} S_F(x_i) \le \frac{C_p^q}{\left(2^2 \frac{M_p - L_p^f}{(p+1)!} \cdot \frac{M_q - L_q^g}{(q+1)!}\right)^{\frac{\min(p,q)}{p+q+2}}} \cdot \frac{(F(x_0) - F^*)^{\frac{2\min(p,q)}{p+q+2}}}{k^{\frac{2\min(p,q)}{p+q+2}}}.$$
  However, the proof (lines 410–418) bounds $S_F(x_{i+1})$ via Eq. (21) and sums over $i = 0, \dots, k - 1$, which controls $\min_{i = 1 : k} S_F(x_i)$ and does not control $S_F(x_0)$. When $k = 1$, $\min_{i = 0 : 0} S_F(x_i) = S_F(x_0)$ depends solely on the initial point $x_0$ and can exceed the right-hand side of Eq. (17) by making $F(x_0) - F^*$ arbitrarily small while keeping $S_F(x_0) = 1$.
- **Lean counterexample**: `erratum1_theorem2_counterexample` (`Papers/arxiv_2401_05063/Errata.lean`), constructed on $E = \mathbb{R}$ with $p = q = 1$, $f \equiv 0$, $g \equiv 0$, $\psi(x) = |x|$, $L_p = L_q = 1$, $M_p = M_q = 2$, $x_0 = \frac{1}{100}$, and $x_{k+1} = 0$ for all $k \ge 0$, where $k = 1$ gives $\min_{i=0:0} S_F(x_i) = S_F(x_0) = 1 > \frac{6}{10}$ on the right-hand side of Eq. (17).
- **Formalized statement**: Taking the minimum over $i \in \{1, \dots, k\}$ (`Finset.Icc 1 k`) for every $k \ge 1$ restores the exact bound of Eq. (17) (`erratum1_theorem2_repair` in `Papers/arxiv_2401_05063/Errata.lean` and `theorem2_global_rate` in `Papers/arxiv_2401_05063/GlobalConvergence.lean`).

---

### 2. Global Smoothness in Assumption 3.1 (`Assumption1`) and Constant-Level Hypothesis in Theorem 5.1

- **Compiled source location (`arXiv:2401_05063v1`)**: `higherorderDC_0.tex`, Section 3, Assumption 3.1 (lines 215–225) and Eqs. (9)–(10) (lines 228–232); Section 2, Definition 2 (lines 194–201); Section 5, Theorem 5.1 (line 450).
- **Note**:
  1. Assumption 3.1 states convexity, $p$-/$q$-times differentiability, and Lipschitz continuity of the $p$-th/$q$-th derivatives of $f$ and $g$ on $\mathrm{dom}\,\psi$, whereas Eqs. (9)–(10) state the Taylor remainder bounds for all $x, y \in \mathbb{R}^n$ and Sections 1–4 apply the unrestricted $C^1$ sum rule $\partial(f - g + \psi)(x) = \nabla f(x) - \nabla g(x) + \partial\psi(x)$ at arbitrary points of $\mathrm{dom}\,\psi$ (including boundary points). `Assumption1` (`Papers/arxiv_2401_05063/ModelSubproblem.lean`) formalizes convexity, $C^p$/$C^q$ smoothness, and Lipschitz continuity of the $p$-th/$q$-th derivatives globally on $E$, matching Eqs. (9)–(10) and the unrestricted subdifferential calculus.
  2. In Theorem 5.1 (`theorem3_finite_length_and_convergence` in `Papers/arxiv_2401_05063/KLConvergence.lean`), the constant-level condition $F(\Omega(x_0)) = \{F_*\}$ (`hconst`) binds the parameter $F_*$ of Definition 2 (`SatisfiesPaperKLOn`). Lemma 1's auxiliary disjunction (continuity of $F$ on $\mathrm{dom}\,\psi$ or global subproblem minimality) is not needed: convexity of $\psi$ together with joint continuity of $\nabla T_{p,q}(\cdot;\cdot)$ yields $\lim_{k\to\infty} F(x_k) = F(y)$ for every $y \in \Omega(x_0)$ unconditionally under `Assumption1` and `IsHODCSequence`.

---

### 3. Missing Boundedness Hypothesis in Theorem 5.2 (Section 5, Theorem 5.2)

- **Compiled source location (`arXiv:2401_05063v1`)**: `higherorderDC_0.tex`, Section 5, Theorem 5.2 (lines 501–506).
- **Note**:
  Unlike Lemma 1 (line 435) and Theorem 5.1 (line 450), Theorem 5.2 omits the hypothesis that the sequence $(x_k)_{k \ge 0}$ generated by Algorithm HO-DC is bounded. Even when $F$ is smooth, semi-algebraic, coercive on no unbounded ray, and satisfies Assumption 3.1 with a unique global minimizer at $0$, an HO-DC sequence started on an asymptotically flat tail can diverge monotonically to $+\infty$.
- **Lean counterexample**: `erratum2_theorem4_counterexample` (`Papers/arxiv_2401_05063/Theorem4Erratum.lean`), constructed on $E = \mathbb{R}$ with $p = q = 1$, $f(x) = \frac{x^2}{(1 + x^2)^2} + 2 x^2$, $g(x) = 2 x^2$, $\psi(x) = 0$ (so $F(x) = \frac{x^2}{(1 + x^2)^2}$ is semi-algebraic with $L_p = 10$, $L_q = 4$, and global minimizer $0$), $M_p = 11$, $M_q = 5$, and $x_0 = 2$, whose exact HO-DC iterates satisfy $2 \le x_k < x_{k+1}$ and $x_k \to +\infty$, admitting no limit in $\mathbb{R}$.
- **Formalized statement**: Adding boundedness of $(x_k)_{k \ge 0}$ (`Bornology.IsBounded (Set.range x)`) restores whole-sequence convergence to a stationary point $x^*$ together with the sublinear rate for $(r - 1)\min(p, q) < 1$ and linear rate for $(r - 1)\min(p, q) \ge 1$ (`erratum2_theorem4_repair` in `Papers/arxiv_2401_05063/Theorem4Erratum.lean`, and `theorem4_convergence_and_rates` / `theorem4_of_isSemialgebraicEReal` in `Papers/arxiv_2401_05063/KLConvergence.lean`).

---

### 4. Sufficient Regularization Threshold in Section 6 Line Search (Section 6, Algorithm AHO-DC)

- **Compiled source location (`arXiv:2401_05063v1`)**: `higherorderDC_0.tex`, Section 6, discussion following Algorithm AHO-DC (line 577).
- **Note**:
  Line 577 states that if $M_p^k \ge \gamma + L_p^f$ and $M_q^k \ge \gamma + L_q^g$, then Theorem 4.1 (Eq. (15)) implies the adaptive descent condition Eq. (30):
  $$F(x_{k+1}) \le F(x_k) - \gamma \|x_{k+1} - x_k\|^{\frac{p+q+2}{2}}.$$
  However, Eq. (15) yields the descent coefficient
  $$2 \left( \frac{M_p - L_p^f}{(p+1)!} \cdot \frac{M_q - L_q^g}{(q+1)!} \right)^{\frac{1}{2}},$$
  which at $M_p = \gamma + L_p^f$ and $M_q = \gamma + L_q^g$ evaluates to $\frac{2\gamma}{\sqrt{(p+1)!(q+1)!}} < \gamma$ whenever $(p+1)!(q+1)! > 4$ (in particular, for every pair $(p, q)$ other than $p = q = 1$).
- **Lean counterexample**: `erratum3_adaptive_hodc_counterexample` (`Papers/arxiv_2401_05063/Errata.lean`), verifying that for $p = q = 2$, $L_p = L_q = 1$, and $\gamma = 1$, setting $M_p = \gamma + L_p = 2$ and $M_q = \gamma + L_q = 2$ gives a Theorem 4.1 descent coefficient of $\frac{1}{3} < 1 = \gamma$.
- **Formalized statement**: Requiring $M_p \ge L_p^f + \frac{(p+1)!}{2}\gamma$ and $M_q \ge L_q^g + \frac{(q+1)!}{2}\gamma$ guarantees $2 \sqrt{\frac{M_p - L_p^f}{(p+1)!}\frac{M_q - L_q^g}{(q+1)!}} \ge \gamma$, ensuring that every subproblem step satisfying `m_p^q(y; x) ≤ F(x)` satisfies Eq. (30) and that the doubling line search in Algorithm AHO-DC terminates in finitely many steps (`erratum3_adaptive_hodc_repair` and `erratum3_adaptive_hodc_finite_termination` in `Papers/arxiv_2401_05063/Errata.lean`, and `adaptive_line_search_terminates` in `Papers/arxiv_2401_05063/AdaptiveHODC.lean`).

## Source & Attribution

- **Title**: *Higher-order tensor methods for minimizing difference of convex functions*
- **Author(s)**: Ion Necoara
- **Copyright**: Copyright © 2024 Ion Necoara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.05063 (`arXiv:2401.05063v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a complete, `sorry`-free formalization in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of `arXiv:2401.05063v1` (Sections 1–6). No `megatheorem`s or open-conjecture hypotheses are used; every result in the paper—including higher-order smoothness of the log-sum-exp and logistic regression objectives, Nesterov convexity of regularized Taylor approximations, the one-dimensional convex reformulation of the cubic regularized Newton subproblem, two-term and geometric objective descent, global sublinear stationarity residual bounds, cluster-set properties via Ostrowski's theorem, finite-length whole-sequence convergence under the Kurdyka–Łojasiewicz (KL) property, sublinear and linear convergence rates for semi-algebraic objectives, and finite line-search termination with uniform parameter bounds for the adaptive AHO-DC variant—is proved unconditionally under standard Lean axioms. Three minor statement discrepancies in the compiled source and the global smoothness convention in `Assumption1` are documented in `## Formalization Notes`.

## Main Results

1. **Higher-Order Smoothness of Log-Sum-Exp & Hessian Taylor Remainder (`LogSumExpSmooth.lean`)**:
   - For $p \ge 2$ and any $C^p$ functional $\phi : E \to \mathbb{R}$ with $L_p^\phi$-Lipschitz $p$-th derivative on a real inner product space, establishes the second-derivative Taylor remainder bound $\|\nabla^2 \phi(y) - \nabla^2 T_p^\phi(y; x)\| \le \frac{L_p^\phi}{(p-1)!}\|y - x\|^{p-1}$ (`norm_fderiv_fderiv_sub_highOrderTaylorPoly_le`, `norm_hessianOp_sub_highOrderTaylorPoly_le`, Eq. (6)).
   - Proves $C^\infty$ smoothness, global convexity, directional cumulant identities of orders $1, 2, 3, 4$, unit-ball diagonal bounds, and Lipschitz continuity of the $p$-th derivative for $p \in \{1, 2, 3\}$ for the log-sum-exp functional $\phi(x) = \log(\sum_{i=1}^m e^{\langle a_i, x\rangle})$ and binary logistic regression loss (`exists_hasLipschitzIteratedDeriv_logSumExpLinear`, `exists_hasLipschitzIteratedDeriv_logisticLoss`, Example 1).

2. **DC Objective, Surrogate Model & Subproblem Reformulations (`ModelSubproblem.lean`, `SubproblemConvexity.lean`)**:
   - Formalizes the extended-real composite DC objective $F(x) = f(x) + \psi(x) - g(x)$ (`dcObj`, Eq. (1)), limiting-subdifferential stationarity $0 \in \partial F(x)$ (`IsStationaryPoint`, Eq. (2)), standing assumptions (`Assumption1`, Assumption 3.1), the surrogate model $m_p^q(y; x)$ (`hoDcModel`, Eq. (11)), fixed-point stationarity equivalence (`isStationaryPoint_hoDcModel_self_iff`), and Algorithm HO-DC (`IsHODCSequence`, Eqs. (12)–(13)).
   - Proves Nesterov convexity of $y \mapsto T_p^f(y; x) + \frac{M_p}{(p+1)!}\|y - x\|^{p+1}$ for $M_p \ge p L_p^f$ (`convexOn_regularizedTaylorPoly_of_ge_mul`) and epigraph convexity of $m_p^1(\cdot; x)$ (`convex_epigraph_hoDcModel_of_one`).
   - Proves convexity, weak duality, secular optimality (`isMinOn_cubicSubproblem_of_secular`), and existence of secular roots in positive-definite and nondegenerate spectral regimes (`exists_secular_root_of_posDef`, `exists_secular_root_of_nondegenerate`) for the cubic regularized Newton subproblem (Eq. (14)).

3. **Objective Descent & Global Stationarity Residual Rate (`GlobalConvergence.lean`)**:
   - Proves Theorem 4.1: geometric objective descent $F(x_{k+1}) \le F(x_k) - 2 \sqrt{\frac{M_p - L_p^f}{(p+1)!}\frac{M_q - L_q^g}{(q+1)!}} \|x_{k+1} - x_k\|^{\frac{p+q+2}{2}}$ (`theorem1_descent`, Eq. (15)), summability of $\|x_{k+1} - x_k\|^{\frac{p+q+2}{2}}$, and $\lim_{k \to \infty} \|x_{k+1} - x_k\| = 0$ (`theorem1_summable_and_tendsto`).
   - Proves Theorem 4.2: the subgradient norm bound $S_F(x_{k+1}) \le C_p^q \|x_{k+1} - x_k\|^{\min(p,q)}$ (`theorem2_subgradient_bound`, Eq. (21)), the global sublinear rate $\min_{1 \le i \le k} S_F(x_i) = \mathcal{O}(k^{-\frac{2\min(p,q)}{p+q+2}})$ (`theorem2_global_rate`, Eq. (17)), stationarity of every cluster point (`theorem2_limit_point_stationary`), and existence of convergent subsequences under boundedness or coercivity (`theorem2_exists_subseq_converges_of_isBounded`, `theorem2_exists_subseq_converges_of_coercive`).

4. **Kurdyka–Łojasiewicz Convergence & Explicit Rates (`KLConvergence.lean`)**:
   - Formalizes Definition 2 (`SatisfiesPaperKLOn`, Eq. (7)) and the semi-algebraic KL exponent inequality (`SatisfiesSemiAlgebraicKLOn`, Eq. (8)).
   - Proves Lemma 1 (`lemma1_clusterSet_properties`): nonemptiness, compactness, Ostrowski connectedness, stationarity, and constant finite objective value $F_*$ on the cluster-point set $\Omega(x_0)$.
   - Proves Theorem 5.1 (`theorem3_finite_length_and_convergence`): finite step length $\sum_{k=0}^\infty \|x_{k+1} - x_k\| < \infty$ and whole-sequence convergence to a stationary point $x^*$ for both $p \le q$ and $p > q$.
   - Proves Theorem 5.2 (`theorem4_convergence_and_rates`, `theorem4_of_isSemialgebraicEReal`): sublinear rate $\mathcal{O}(k^{-\frac{(r-1)\min(p,q)}{1 - (r-1)\min(p,q)}})$ when $(r-1)\min(p,q) < 1$ and linear rate $\mathcal{O}(\rho^k)$ when $(r-1)\min(p,q) \ge 1$, plus unconditional derivation for semi-algebraic composite objectives on Euclidean space.

5. **Adaptive HO-DC Line Search & Intended-Domain Witness (`AdaptiveHODC.lean`)**:
   - Formalizes Algorithm AHO-DC (`IsAdaptiveHODCSequence`, Eqs. (29)–(30)), finite line-search termination (`adaptive_line_search_terminates`), uniform upper bounds on active regularization parameters (`adaptive_params_uniform_upper_bound`), and global sublinear stationarity rate and cluster-point stationarity (`adaptive_theorem2_global_rate`, `adaptive_theorem2_limit_point_stationary`).
   - Provides a concrete non-degenerate intended-domain joint satisfiability witness on `EuclideanSpace ℝ (Fin 2)` (`exists_nontrivial_joint_hodc_witness`) with $p = 2$, $q = 1$, $f(x) = \|x\|^2$, $g(x) = \frac{1}{2}\|x\|^2$, and $\psi(x) = |x_1| + |x_2|$.

## Section-to-Module Mapping

| Paper Section | Informal Content | Lean Module(s) |
|:--- |:--- |:--- |
| Section 1 (Eqs. (1)–(2)) | Composite DC minimization problem and first-order stationarity | `Papers/arxiv_2401_05063/ModelSubproblem.lean` |
| Section 2 (Example 1, Eq. (6), Definition 2, Eqs. (7)–(8)) | Log-sum-exp smoothness, Hessian Taylor bound, subdifferential, and KL property | `Papers/arxiv_2401_05063/LogSumExpSmooth.lean`, `Papers/arxiv_2401_05063/KLConvergence.lean` |
| Section 3 (Assumption 3.1, Eqs. (11)–(14)) | Assumptions, surrogate model, Algorithm HO-DC, Nesterov convexity, and cubic Newton 1D reformulation | `Papers/arxiv_2401_05063/ModelSubproblem.lean`, `Papers/arxiv_2401_05063/SubproblemConvexity.lean` |
| Section 4 (Theorem 4.1, Eq. (15), Theorem 4.2, Eqs. (17), (21)) | Objective descent, step summability, global sublinear stationarity rate, and cluster-point stationarity | `Papers/arxiv_2401_05063/GlobalConvergence.lean` |
| Section 5 (Lemma 1, Theorem 5.1, Theorem 5.2) | Cluster-set properties, finite-length convergence under KL, and sublinear/linear rates | `Papers/arxiv_2401_05063/KLConvergence.lean` |
| Section 6 (Eqs. (29)–(30)) | Adaptive Algorithm AHO-DC, finite line-search termination, uniform parameter bounds, and convergence | `Papers/arxiv_2401_05063/AdaptiveHODC.lean` |
| Formalization Notes | Statement discrepancies, counterexamples, and amended formulations | `Papers/arxiv_2401_05063/Errata.lean`, `Papers/arxiv_2401_05063/Theorem4Erratum.lean`, `## Formalization Notes` |
