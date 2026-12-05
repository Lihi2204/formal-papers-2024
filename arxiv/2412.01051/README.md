# An Efficient Unsupervised Framework for Convex Quadratic Programs via Deep Unrolling (`arXiv:2412.01051v1`)

Formalization in Lean 4 of the mathematical definitions, unrolled network architectures, KKT residual characterizations, and convergence/complexity theorems of *An Efficient Unsupervised Framework for Convex Quadratic Programs via Deep Unrolling* (`arXiv:2412.01051v1`).

## Formalization Notes

The notes below record mathematical statement and formula discrepancies observed while formalizing *An Efficient Unsupervised Framework for Convex Quadratic Programs via Deep Unrolling* (`arXiv:2412.01051v1`, `{iclr2025_conference.tex,PDQP.tex,PDQP-Net.tex}`). Each entry cites the exact compiled location, supplies a compiling counterexample in `namespace Papers.arxiv_2412_01051` satisfying the standing assumptions, and states the sharp repaired formalization.

---

### 1. Two-Sided ReLU Box Projection Missing Outer Upper Subtraction

- **Source location**: `iclr2025_conference.tex`, line 282 (Section 3.1) and line 1599 (Appendix F).
- **Note**: Both displays write the two-sided extended-box projection operator as
  $$\Pi^x_{[l,u]}(x) = x + \mathcal{I}_l \cdot \mathrm{ReLU}\bigl(l - (x - \mathcal{I}_u \cdot \mathrm{ReLU}(x - u))\bigr),$$
  omitting the outer term $-\mathcal{I}_u \cdot \mathrm{ReLU}(x - u)$. In Appendix F Case 1 ($x \ge u$, lines 1600), the derivation nonetheless evaluates the projection as $x - x + u = u$, which corresponds to composing the lower clamping operator after the upper clamping operator. Without the outer subtraction, inputs exceeding an active upper bound $u_i$ are not clamped down to $u_i$.
- **Counterexamples**:
  - `literalReluBoxScalar_true_true_sub_reluBoxScalar` (`ProjectionAndAlignment.lean`) proves `literalReluBoxScalar true true l u t - reluBoxScalar true true l u t = NeuralNetwork.relu (t - u)`.
  - `exists_literalReluBoxProj_counterexample_fin2` (`ProjectionAndAlignment.lean`) constructs a strictly convex two-variable box-constrained QP (`Q = 1`, `A = 1`, $l = (0, 0)$, $u = (1, 1)$) at $x = (2, 0)$ where `M.literalReluBoxProj x ≠ BoxProjection.extendedEuclideanBoxProj M.extLower M.extUpper x` and `¬ M.InPrimalBox (M.literalReluBoxProj x)`.
- **Amended formalization**: `reluBoxScalar` defines the composition `reluLowerScalar hasL l (reluUpperScalar hasU u t)`, and `QPInstance.reluBoxProj` is proved unconditionally equal to `BoxProjection.extendedEuclideanBoxProj M.extLower M.extUpper` and `GameTheory.hilbertProjection` across all bound-mask combinations (`QPInstance.reluBoxProj_eq_extendedEuclideanBoxProj`, `QPInstance.reluBoxProj_eq_hilbertProjection`).

---

### 2. Appendix G Constraint Residual Sign in `CV`

- **Source location**: `iclr2025_conference.tex`, line 1625 (Appendix G).
- **Note**: Line 1625 defines the constraint violation vector as
  $$\mathbf{CV} = Ax - b + \mathrm{ReLU}(b - Ax) \cdot \mathcal{I}_y.$$
  On an inequality row ($\mathcal{I}_{y,j} = 1$, where primal feasibility requires $(Ax)_j \ge b_j$), this simplifies to $(Ax)_j - b_j + \max(b_j - (Ax)_j, 0) = \max((Ax)_j - b_j, 0)$, which vanishes on infeasible coordinates $(Ax)_j < b_j$ and is strictly positive on strictly feasible coordinates $(Ax)_j > b_j$.
- **Counterexample**: `exists_literalConstraintsViol_counterexample_fin2` (`KKTLossAndGap.lean`) exhibits a strictly convex `Fin 2` box-and-inequality QP (`Q = 1`, `A = 1`, $b = (1, 1)$, $l = (0, 0)$, $u = (3, 3)$) together with an infeasible point $x_{\mathrm{infeas}} = (0, 0)$ satisfying `literalConstraintsViol xInfeas = 0` and a strictly feasible KKT optimum $x_{\mathrm{opt}} = (2, 2)$ satisfying `literalConstraintsViol xOpt ≠ 0`.
- **Amended formalization**: `QPInstance.constraintsViol` defines $(Ax - b) - \mathrm{ReLU}(Ax - b) \cdot \mathcal{I}_y$, which equals $-\max(b - Ax, 0)$ on inequality rows and $Ax - b$ on equality rows; `QPInstance.constraintsViol_eq_zero_iff` proves `M.constraintsViol x = 0 ↔ M.SatisfiesLinearConstraints x`, and `QPInstance.unsupervisedKKTLoss_eq_zero_iff` establishes exact KKT equivalence under positive normalization denominators.

---

### 3. Equation (3) Printing $c^\top y$ Instead of $c^\top x$

- **Source location**: `iclr2025_conference.tex`, line 401 (Section 3.3, Equation (3)).
- **Note**: Equation (3) writes $r_{\mathrm{gap}} \coloneqq x^\top Q x + c^\top y - y^\top b - \lambda^\top l + \mu^\top u$ with $c^\top y$ in place of $c^\top x$ (which is undefined whenever $m \neq n$, and generally nonzero at KKT points even when $m = n$; Appendix C line 1407 and Appendix G line 1647 write $c^\top x$).
- **Counterexample**: `exists_literalEq3Gap_counterexample_fin2` (`KKTLossAndGap.lean`) constructs a strictly convex `Fin 2` equality-constrained QP (`Q = 1`, `A = 1`, $c = (2, 0)$, $b = (-1, 0)$) with KKT optimal pair $x^* = (-1, 0)$, $y^* = (1, 0)$, $\lambda = \mu = 0$ where `M.primalDualGap xStar yStar = 0`, whereas $x^{*\top} Q x^* + c^\top y^* - y^{*\top} b - 0^\top l + 0^\top u = 4 \neq 0$.
- **Amended formalization**: `QPInstance.primalDualGap` is defined as $|P(x) - D(x, y) - \mathbf{RCC}(x, y)|$ using $c^\top x$, vanishing at every KKT point (`QPInstance.primalDualGap_eq_zero_of_isKKTPoint`).

---

### 4. Proposition 3.2 / Appendix C Gap Perturbation Bound Missing $2 Q x^*$

- **Source location**: `iclr2025_conference.tex`, lines 343 (Proposition 3.2) and 1433, 1438 (Appendix C).
- **Note**: Proposition 3.2 and Appendix C state
  $$r_{\mathrm{gap}}(x_0, y_0) \le \|Q\| \|x_0 - x^*\|^2 + \|c\| \|x_0 - x^*\| + \|b\| \|y_0 - y^*\| + R,$$
  because the second-order Taylor expansions of $|P(x_0) - P(x^*)|$ and $|D(x_0, y_0) - D(x^*, y^*)|$ at lines 1433 and 1438 drop the first-order Hessian term $\langle Q x^*, x_0 - x^* \rangle$. When $Q x^* \neq 0$, both $|r_{\mathrm{gap}}(x_0, y_0)|$ and the normalized gap $\widehat{r}_{\mathrm{gap}}(x_0, y_0)$ can exceed the stated right-hand side.
- **Counterexample**: `exists_primalDualGap_literal_bound_counterexample_fin2` (`KKTLossAndGap.lean`) exhibits `M = QPInstance.mkEqQP 1 1 !₂[1, 0] 0` with KKT optimum $(x^*, y^*) = ((1, 0), (1, 0))$ and $(x_0, y_0) = ((5/4, 0), (1, 0))$ ($\varepsilon = 1/4$), where `M.primalDualGap x₀ y₀ = 9/16` and `M.relPrimalDualGap (1/4) x₀ y₀ = 6/11`, while the literal bound evaluates to $1/16$.
- **Amended formalization**: `QPInstance.primalDualGap_le_of_isKKTPoint` proves the sharp bound with linear coefficient $\|c + 2 Q x^*\|$, `QPInstance.primalDualGap_le_norm_mul_of_isKKTPoint` and `QPInstance.relPrimalDualGap_le_of_isKKTPoint` prove the norm-factored bound with $\|c\| + 2\|Q\|\|x^*\|$ (under positive denominator), and `QPInstance.primalDualGap_le_literal_of_mulVec_eq_zero` recovers $\|c\|$ in the special case $Q x^* = 0$.

---

### 5. Appendix B / Algorithms 1–2 Momentum Weight $\beta_k = (k+2)/2$, Update Order, and Omitted Restarts

- **Source location**: `iclr2025_conference.tex`, lines 1308 and 1353–1360 (Theorem B.1, Appendix B), `PDQP.tex` (Algorithm 1), and `PDQP-Net.tex` (Algorithm 2).
- **Note**:
  1. Appendix B line 1308 specifies $\beta_k = (k + 2)/2$ in the parameter conventions of restarted accelerated PDHG, while Algorithms 1–2 write $\bar{x}^{k+1} = (1 - \beta_k)\bar{x}^k + \beta_k x^{k+1}$ and $x_{md}^k = (1 - \beta_k)\bar{x}^k + \beta_k x^k$. The convex-combination averaging weight in accelerated PDHG is the reciprocal $\beta_k^{-1} = 2 / (k + 2) \in (0, 1]$, whereas $\beta_k = (k + 2)/2 > 1$ for $k \ge 1$.
  2. Algorithms 1–2 update $x^{k+1}$ before $y^{k+1}$ in a single un-restarted loop, whereas restarted accelerated PDHG (invoked in Appendix B via Theorem B.1) updates $y^{k+1}$ first from $x^k + \theta_k(x^k - x^{k-1})$, updates $x^{k+1}$ second using $y^{k+1}$, averages $(x, y)$ with reciprocal weight $2 / (k + 2)$, and restarts every $K$ inner steps from $(\bar{x}^K, \bar{y}^K)$.
- **Counterexamples**:
  - `exists_literalAppendixB_xBar_escape_fin2` (`StronglyConvexUnrolling.lean`) exhibits a strictly convex $[0, 1]^2$ box-constrained QP under `literalAppendixBSchedule` where $\bar{x}^2_0 = 5/4 > 1$, leaving the primal box $[0, 1]^2$.
  - `Optimization.exists_nonconvex_beta_step_norm_gt` (`PaperLib/Optimization/FirstOrder/AcceleratedPDHG.lean`) verifies that `(1 - (3/2)) • xBar + (3/2) • x` exits both the closed unit Euclidean ball and $[0, 1]^2$.
  - `exists_pdqpStep_ne_apdhgInnerStep_fin2` (`RestartedConvergence.lean`) exhibits a convex equality-constrained `Fin 2` QP where primal-first `pdqpIter` with $\beta_k = (k+2)/2$ diverges from dual-first `Optimization.apdhgInnerIter` at steps $1$ and $2$ and sends $\bar{x}^2$ outside the convex hull of $\bar{x}^1$ and $x^2$.
  - `not_tendsto_literalAppendixB_eqQP_fin2` (`StronglyConvexUnrolling.lean`) proves that on `QPInstance.mkEqQP 1 1 !₂[1, 0] 0` with unique KKT solution $((1, 0), (1, 0))$, un-restarted single-loop `pdqpIter` under `literalAppendixBSchedule` at $K = 1$ satisfies `(pdqpIter M sched k).x 0 ≤ 0` for all $k \ge 13$ and does not converge to $(x^*, y^*)$.
- **Amended formalization**:
  - For strongly convex, smooth box-constrained QPs ($A = 0$, $\mu I \preceq Q \preceq L I$), `StronglyConvexUnrolling.lean` proves linear convergence and $\mathcal{O}(\log(1/\varepsilon))$ neuron/parameter complexity directly for the unmodified single-loop architecture `pdqpAlignedNet` using `constPDQPSchedule (2 / (μ + L))` (`pdqpAlignedNet_predict_linear_convergence_of_isSpecBounded`, `pdqpAlignedNet_boxPDQPNetDepth_le_eps`).
  - For equality-constrained convex QPs satisfying local quadratic growth of the proximal-smoothed duality gap, `RestartedPDHG.lean` and `RestartedConvergence.lean` formalize restarted accelerated PDHG (`Optimization.restartedAPDHG`) and the matching restarted unrolled network `RestartedAPDHGNet` (`mkRestartedAPDHGNet`, `restartedAPDHGNet_linear_convergence`, `restartedAPDHGNet_eps_accuracy_and_log_complexity`).

---

### 6. Appendix B Iteration-Count Formula $k(\varepsilon) = \lfloor \frac{1}{C} \log_\rho \varepsilon \rfloor + 1$

- **Source location**: `iclr2025_conference.tex`, line 1370 (Appendix B).
- **Note**: To guarantee $C \rho^{k(\varepsilon)} \le \varepsilon$ for $C > 0$, $\rho \in (0, 1)$, and $\varepsilon > 0$, line 1370 selects $k(\varepsilon) = \lfloor \frac{1}{C} \log_\rho \varepsilon \rfloor + 1$, placing $1/C$ outside the logarithm instead of taking $\log_\rho(\varepsilon / C)$.
- **Counterexample**: `exists_literal_step_count_counterexample` (`StronglyConvexUnrolling.lean`) shows for $C = 2$, $\rho = 1/2$, $\varepsilon = 1/2$ that $\lfloor (1/2) \log_{1/2}(1/2) \rfloor + 1 = 1$ yields $C \rho^1 = 1 > 1/2 = \varepsilon$.
- **Amended formalization**: `sharp_step_count_le_eps` (`StronglyConvexUnrolling.lean`) proves $C \rho^k \le \varepsilon$ whenever $k \ge \lceil \log_\rho(\varepsilon / C) \rceil$, matching `boxPDQPNetDepth` and `restartCount`.

## Source & Attribution

- **Title**: *An Efficient Unsupervised Framework for Convex Quadratic Programs via Deep Unrolling*
- **Author(s)**: Linxin Yang, Bingheng Li, Tian Ding, Jianghua Wu, Akang Wang, Yuyi Wang, Jiliang Tang, Ruoyu Sun, Xiaodong Luo
- **Copyright**: Copyright © 2024 Linxin Yang, Bingheng Li, Tian Ding, Jianghua Wu, Akang Wang, Yuyi Wang, Jiliang Tang, Ruoyu Sun, Xiaodong Luo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.01051 (`arXiv:2412.01051v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Axioms**: Every theorem and lemma across this formalization and its supporting first-order optimization modules is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero axiomatized external theorems, and zero open-conjecture hypotheses.
- **Mathematical Coverage**: Covers all formalizable compiled mathematical claims in `{iclr2025_conference.tex,PDQP.tex,PDQP-Net.tex}` (`arXiv:2412.01051v1`), including:
  - Convex QP formulation, extended-box feasibility, saddle-point Lagrangian, and KKT optimality conditions (Sections 2.1–2.2, 3.3, Appendices G–H).
  - Unbounded/masked ReLU projection operators and their exact identification with Euclidean Hilbert projections onto extended coordinate boxes (Section 3.1, Appendix F).
  - Exact trajectory alignment between channel-expanded `PDQPNet` (Algorithm 2) and `PDQP` (Algorithm 1) across all problem dimensions `(n, m)` and arbitrary initializations `(x₀, y₀)` (Theorem 3.1, Appendix A).
  - Linear convergence and $\mathcal{O}(\log(1/\varepsilon))$ neuron and parameter complexity for unmodified single-loop `PDQPNet` on strongly convex box-constrained QPs, and for restarted `RestartedAPDHGNet` on equality-constrained convex QPs satisfying local quadratic growth of the proximal-smoothed duality gap (Proposition 3.1, Remark 3.1, Appendix B).
  - Four-case derivation of the reduced-cost violation (`RCV`), `RCC` dot-product identity, zero-loss KKT optimality equivalence for `unsupervisedKKTLoss`, and second-order Taylor perturbation bounds on `primalDualGap` and `relPrimalDualGap` (Proposition 3.2, Section 3.3, Appendices C, G, H).
- **Source Discrepancies**: Six statement discrepancies in `arXiv:2412.01051v1` were identified during formalization; each has a compiling two-variable Lean counterexample and a sharp amended theorem documented in `## Formalization Notes`.
- **Out-of-Scope Empirical Sections**: Section 4 (Tables 1–5, Figures 2–3), Appendix D (QPLIB/Maros–Mészáros/SYN dataset statistics), and Appendix E (time-profiling benchmarks) report empirical numerical experiments in PyTorch/`PDQP.jl` rather than mathematical theorems and are not formalized.

## Module Architecture

### Reusable First-Order Optimization Library (`PaperLib/Optimization/FirstOrder/`)

- [`PaperLib/Optimization/FirstOrder/SmoothedDualityGap.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/SmoothedDualityGap.lean): equality-constrained QP Lagrangian, saddle-point set characterization and convexity/closedness, proximal-smoothed duality gap (`Optimization.qpSmoothedGap`), local quadratic growth (`Optimization.HasSmoothedGapQuadGrowth`), and `Fin 2` non-vacuity/sharpness witnesses.
- [`PaperLib/Optimization/FirstOrder/AcceleratedPDHG.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/AcceleratedPDHG.lean): inner accelerated PDHG epoch (`Optimization.apdhgInnerStep`, `Optimization.apdhgEpoch`), ergodic Lagrangian telescoping, iterate ball containment, $\mathcal{O}(1/K)$ smoothed-gap decay, and `Fin 2` witnesses.
- [`PaperLib/Optimization/FirstOrder/RestartedPDHG.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/RestartedPDHG.lean): outer restart loop (`Optimization.restartedAPDHG`), simultaneous ball containment and $\exp(-r)$ linear distance contraction under quadratic growth, and $\mathcal{O}(\log(1/\varepsilon))$ restart complexity (`Optimization.infDist_restartedAPDHG_le_of_eps`).

Built atop existing `PaperLib.Optimization.NonlinearProgramming.QuadraticProgram`, `PaperLib.Optimization.BoxProjection.ExtendedBox`, `PaperLib.NumericalAnalysis.NeuralNetwork.Operations`, and `TauCeti.Analysis.Matrix.L2OpNorm`.

### Paper Formalization (`Papers/arxiv_2412_01051/`, `namespace Papers.arxiv_2412_01051`)

- [`Papers/arxiv_2412_01051.lean`](Papers/arxiv_2412_01051/): umbrella module re-exporting all five submodules.
- [`Defs.lean`](Papers/arxiv_2412_01051/Defs.lean): `QPInstance` (with `mkStandardBoxQP` and `mkEqQP`), extended-box maps, `IsConvex`, `IsPrimalOptimal`, `IsKKTPoint`, scalar/vector/matrix ReLU projections, `PDQPStepSchedule`, `pdqpIter`, `PDQPNet`, `pdqpNetLayerStep`, `primalGrad`, `reducedCostViol`, `reducedCostContrib`, `primalDualGap`, and `unsupervisedKKTLoss`.
- [`ProjectionAndAlignment.lean`](Papers/arxiv_2412_01051/ProjectionAndAlignment.lean): case-by-case validation of `reluLowerProj`, `reluUpperProj`, `reluBoxProj`, and `reluDualProj` against `BoxProjection.extendedEuclideanBoxProj` and `GameTheory.hilbertProjection`; explicit 1-channel `pdqpAlignedNet` construction via `NeuralNetwork.ANN.idRelu₁`; exact trajectory alignment (`exists_pdqpNet_aligning_pdqp`, `exists_uniform_pdqpNet_aligning_pdqp`); and `literalReluBoxProj` counterexample.
- [`KKTLossAndGap.lean`](Papers/arxiv_2412_01051/KKTLossAndGap.lean): KKT sufficiency (`isPrimalOptimal_of_isKKTPoint`) and necessity (`exists_isKKTPoint_of_isPrimalOptimal`), saddle-point equivalence (`isSaddlePoint_saddleLagrangian_iff`), four-case `RCV` formulas, `RCC` dot-product identity, zero-loss optimality equivalence (`unsupervisedKKTLoss_eq_zero_iff`, `isPrimalOptimal_of_unsupervisedKKTLoss_eq_zero`), repaired second-order Taylor bounds on `primalDualGap` and `relPrimalDualGap`, joint `Fin 2` witness, and counterexamples for `literalConstraintsViol`, literal Eq. (3), and literal Prop. 3.2.
- [`StronglyConvexUnrolling.lean`](Papers/arxiv_2412_01051/StronglyConvexUnrolling.lean): spectral strong-convexity and Polyak/Nesterov gradient contraction (`inner_mulVec_sq_le_of_isSymm`, `norm_sub_smul_mulVec_le`), linear convergence and $\mathcal{O}(\log(1/\varepsilon))$ neuron/parameter complexity of single-loop `pdqpAlignedNet` on strongly convex box QPs (`pdqpAlignedNet_predict_linear_convergence_of_isSpecBounded`, `pdqpAlignedNet_boxPDQPNetDepth_le_eps`, `pdqpAlignedNet_neuronCount_isBigO_log`, `pdqpAlignedNet_paramCount_isBigO_log`), anisotropic `Fin 2` non-vacuity witness, and concrete counterexamples for `literalAppendixBSchedule` and Appendix B step counts.
- [`RestartedConvergence.lean`](Papers/arxiv_2412_01051/RestartedConvergence.lean): equality-constrained KKT-to-saddle-point equivalence (`mkEqQP_isKKTPoint_iff_mem_qpEqSaddleSet`), linear convergence of `Optimization.restartedAPDHG` on `QPInstance.mkEqQP` (`mkEqQP_restartedAPDHG_linear_convergence`), restarted unrolled network `RestartedAPDHGNet`, exact epoch/outer alignment (`restartedAPDHGNet_eval_eq`), linear convergence and $\mathcal{O}(\log(1/\varepsilon))$ neuron/parameter complexity (`restartedAPDHGNet_linear_convergence`, `restartedAPDHGNet_eps_accuracy_and_log_complexity`), non-vacuity witness, and `pdqpStep` vs `Optimization.apdhgInnerStep` comparison witness.

## Summary of Main Theorems

| Paper reference | Key Lean declaration(s) |
|:--- |:--- |
| Section 2.1–2.2, 3.3 (Eqs. (1)–(2)) | `QPInstance.isPrimalOptimal_iff_exists_isKKTPoint`, `QPInstance.isSaddlePoint_saddleLagrangian_iff` |
| Section 3.1, Appendix F | `QPInstance.reluBoxProj_eq_extendedEuclideanBoxProj`, `QPInstance.reluDualProj_eq_extendedEuclideanBoxProj` |
| Section 3.1, Alg. 1–2, Thm. 3.1 | `pdqpAlignedNet_stateSeq_eq`, `exists_pdqpNet_aligning_pdqp`, `exists_uniform_pdqpNet_aligning_pdqp` |
| Section 3.1, Prop. 3.1, Rem. 3.1 (strongly convex box QP) | `pdqpAlignedNet_predict_linear_convergence_of_isSpecBounded`, `pdqpAlignedNet_neuronCount_isBigO_log`, `pdqpAlignedNet_paramCount_isBigO_log` |
| Section 3.1, Prop. 3.1, App. B (Thm. B.1, equality QP) | `mkEqQP_restartedAPDHG_linear_convergence`, `restartedAPDHGNet_linear_convergence`, `restartedAPDHGNet_eps_accuracy_and_log_complexity` |
| Section 3.2, Prop. 3.2, App. C | `QPInstance.primalDualGap_le_of_isKKTPoint`, `QPInstance.primalDualGap_le_norm_mul_of_isKKTPoint`, `QPInstance.relPrimalDualGap_le_of_isKKTPoint` |
| Section 3.3, App. G–H | `QPInstance.exists_boundMultipliers_iff_reducedCostViol_eq_zero`, `QPInstance.reducedCostContrib_eq_dotProduct`, `QPInstance.unsupervisedKKTLoss_eq_zero_iff`, `QPInstance.isPrimalOptimal_of_unsupervisedKKTLoss_eq_zero` |
