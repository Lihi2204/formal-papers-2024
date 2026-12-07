# Flexible Optimization for Cyber-Physical and Human Systems (`arXiv:2403.03847v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor statement discrepancies identified while formalizing Andrea Simonetto, *Flexible Optimization for Cyber-Physical and Human Systems* (`main-arXiv.tex`, `arXiv:2403.03847v1`), together with explicit Lean 4 counterexamples verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and sharp amended statements.

---

### 1. Componentwise Chernoff Bound vs. Joint Chance Constraint (Section 2.2, Eq. (8))

- **Source location**: `main-arXiv.tex:173-175` (`arXiv:2403.03847v1`, Section 2.2, Eq. (8), Problem $\textsf{P}_{2,\mathrm{s}} \leftarrow \textsf{P}_{3,\mathrm{s}}$).
- **Statement in source**: For $h : \mathbb{R}^n \to \mathbb{R}^m$, the paper states
  $$\mathbb{P}_{z \sim \mathcal{D}(y)}[h(\mathbold{A}(y) z + \mathbold{b}(y)) > 0] \le \delta \Longleftarrow \mathbb{E}_{z \sim \mathcal{D}(y)}\bigl(\exp[h_j(\mathbold{A}(y) z + \mathbold{b}(y))/u]\bigr) - \delta \le 0, \quad j = 1, \dots, m.$$
- **Note**: For $m = 1$, componentwise Chernoff feasibility implies the joint chance constraint (`Papers.arxiv_2403_03847.chernoffFeasibleSet_subset_jointChanceFeasibleSet_fin_one`). For $m \ge 2$, the componentwise bounds only imply each **individual** chance constraint $\mathbb{P}[h_j > 0] \le \delta$ (`chernoffFeasibleSet_subset_indivChanceFeasibleSet`), not the **joint** union event $\mathbb{P}[\exists j,\; h_j > 0] \le \delta$.
- **Lean counterexample**: `Papers.arxiv_2403_03847.errata_eq7_joint_chernoff_counterexample` ([ChanceConstraints.lean](Papers/arxiv_2403_03847/ChanceConstraints.lean)) constructs $n = 2$, $m = 2$, $u = 1$, $\delta = 3/5$, linear continuous constraints $h(v)_j = 4 v_j - 39/10$, and a discrete probability measure supported on $[-1,1]^2$ for which every componentwise Chernoff constraint is $\le 0$ yet the joint violation probability is $7/10 > 3/5$.
- **Formalization**: Bonferroni union-bound risk splitting restores joint chance feasibility whenever either $\sum_{j=1}^m \mathbb{E}[\exp(h_j/u)] \le \delta$ (`jointChanceFeasibleSet_of_sum_integral_exp_le`) or the per-constraint Chernoff budget is tightened to $\delta / m$ (`chernoffFeasibleSet_div_subset_jointChanceFeasibleSet`).

---

### 2. Theorem 1 Equality and $L^1$ Gradient Deviation Constant $\sqrt{2}$ (Section 3.2, Eq. (16) & Theorem 1)

- **Source location**: `main-arXiv.tex:248-256` (Section 3.2, Eq. (16)), `main-arXiv.tex:259-269` (Section 3.2, Theorem 1), and `main-arXiv.tex:537-540` (Appendix B, Eq. (36)).
- **Statement in source**: Assuming coordinatewise $L^1$ gradient deviation bounds
  $$\mathbb{E}_{\omega \sim \mathcal{D}(y)}\bigl[\|\nabla_y \phi(y,\lambda,\omega) - \mathbb{E}\nabla_y \phi(y,\lambda,z)\|\bigr] \le \frac{\sigma}{\sqrt{2}}, \qquad \mathbb{E}_{\omega \sim \mathcal{D}(y)}\bigl[\|\nabla_\lambda \phi(y,\lambda,\omega) - \mathbb{E}\nabla_\lambda \phi(y,\lambda,z)\|\bigr] \le \frac{\sigma}{\sqrt{2}},$$
  Theorem 1 concludes
  $$\limsup_{k \to \infty} \mathbb{E}[\|p_k - \bar{p}\|] = \frac{\eta \sigma}{1 - \varrho}.$$
- **Note**:
  1. *Equality vs. upper bound*: Only $\limsup_{k\to\infty} \mathbb{E}[\|p_k - \bar{p}\|] \le \cdots$ holds in general; when $\sigma > 0$ and the distribution has zero variance (e.g., Dirac at $0$ while $\sigma = 1$), the iterates stay at $\bar{p}$ and the limsup is $0 \neq \frac{\eta\sigma}{1-\varrho}$.
  2. *$\sqrt{2}$ factor under the literal $L^1$ hypothesis*: Under the $L^1$ bounds in Eq. (16), combining the primal and dual components via $\|(u, v)\|_2 \le \|u\| + \|v\|$ yields total expected saddle-gradient deviation at most $\frac{\sigma}{\sqrt{2}} + \frac{\sigma}{\sqrt{2}} = \sqrt{2}\,\sigma$ rather than $\sigma$ (which can be realized tightly when the primal and dual noises occur on disjoint support events). Replacing Eq. (16) by the second-moment ($L^2$ variance) condition $\mathbb{E}[\|\nabla_y \phi - \mathbb{E}\nabla_y \phi\|^2] \le \sigma^2/2$ and $\mathbb{E}[\|\nabla_\lambda \phi - \mathbb{E}\nabla_\lambda \phi\|^2] \le \sigma^2/2$ gives $\mathbb{E}[\|\psi - \mathbb{E}\psi\|^2] \le \sigma^2$, hence $\mathbb{E}[\|\psi - \mathbb{E}\psi\|] \le \sigma$ by Cauchy–Schwarz/Jensen, yielding $\frac{\eta \sigma}{1 - \varrho}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2403_03847.errata_th1_equality_counterexample` ([StochasticPrimalDual.lean](Papers/arxiv_2403_03847/StochasticPrimalDual.lean)): satisfies `Assumption1`, both `StochasticGradVarBound` and `StochasticGradDevBound` with $\sigma = 1 > 0$, yet $\limsup_{k \to \infty} \mathbb{E}[\|p_k - \bar{p}\|] = 0 \neq \frac{\eta \sigma}{1 - \varrho}$.
  - `Papers.arxiv_2403_03847.errata_th1_sqrt2_counterexample` ([StochasticPrimalDual.lean](Papers/arxiv_2403_03847/StochasticPrimalDual.lean)): constructs i.i.d. `Measure.infinitePi` iterates on `ℕ → Fin 4` satisfying `Assumption1` and the literal $L^1$ bound `StochasticGradDevBound` with $\sigma = 1/10$, $\mu = L = \eta = 1$, $\varepsilon = 0$, $\varrho = 0$, yet achieving $\limsup_{k\to\infty} \mathbb{E}[\|p_k - \bar{p}\|] = \sqrt{2}\,\sigma > \frac{\eta\sigma}{1-\varrho}$.
- **Formalized repairs**:
  - Under the literal $L^1$ hypothesis `StochasticGradDevBound`: `ap2_one_step_expectation_rec_of_devBound` and `th1_stochastic_primal_dual_convergence_of_devBound` prove the sharp upper bound $\limsup_{k\to\infty} \mathbb{E}[\|p_k - \bar{p}\|] \le \frac{\eta (\sqrt{2}\,\sigma)}{1 - \varrho}$.
  - Under the $L^2$ variance hypothesis `StochasticGradVarBound`: `ap2_one_step_expectation_rec_of_varBound` and `th1_stochastic_primal_dual_convergence_of_varBound` prove $\limsup_{k\to\infty} \mathbb{E}[\|p_k - \bar{p}\|] \le \frac{\eta \sigma}{1 - \varrho}$ (with joint nontrivial Bernoulli product-measure witness `th1_nontrivial_stochastic_witness`).

---

### 3. Equality in Truncated Best-Response $W_1$ Sensitivity (Section 4, Eq. (19))

- **Source location**: `main-arXiv.tex:315-317` (`arXiv:2403.03847v1`, Section 4, Eq. (19)).
- **Statement in source**: For the truncated additive shift model (Eq. (17), $z_i \overset{d}{=} [\Psi_i(x_i,\beta_i) + \xi_i]_{-1}^{+1}$), Eq. (19) writes
  $$W_1(\mathcal{D}(y), \mathcal{D}(y')) = \|\Psi(y) - \Psi(y')\| \le \varepsilon \|y - y'\|, \quad \forall y \in Y.$$
- **Note**: Because coordinatewise truncation onto $[-1, 1]^n$ (`clampUnitHyperbox`) is $1$-Lipschitz rather than isometric, the general relation is $W_1(\mathcal{D}(y), \mathcal{D}(y')) \le \|\Psi(y) - \Psi(y')\|$; strict inequality occurs when clamping collapses distinct shifts.
- **Lean counterexample**: `Papers.arxiv_2403_03847.errata_eq18_best_response_w1_equality_counterexample` ([HumanAdaptedAlgorithm.lean](Papers/arxiv_2403_03847/HumanAdaptedAlgorithm.lean)) exhibits $y, y' \in Y$ (`flexDomain 1`), a $1$-Lipschitz shift map $\Psi(y) = x$, and Dirac noise `Measure.dirac 0` where $W_1(\mathcal{D}(y), \mathcal{D}(y')) = 1 < 2 = \|\Psi(y) - \Psi(y')\|$.
- **Formalization**: `wassersteinEDist_bestResponseShiftMeasure_le` and `isEpsilonSensitive_bestResponseShiftMeasure` ([HumanAdaptedAlgorithm.lean](Papers/arxiv_2403_03847/HumanAdaptedAlgorithm.lean)) prove the sharp `W₁ ≤ ‖Ψ y - Ψ y'‖` inequality and deduce $\varepsilon$-sensitivity of `bestResponseShiftMeasure Ψ μ_noise` whenever $\Psi$ is $\varepsilon$-Lipschitz.

---

### 4. Equality in Theorem 2 and Conservative $\sqrt{2}$ Factor (Section 4, Theorem 2 & Appendix C)

- **Source location**: `main-arXiv.tex:321-331` (Section 4, Theorem 2) and `main-arXiv.tex:558-575` (Appendix C, Eqs. (39)–(41)).
- **Statement in source**: Theorem 2 states that under `Assumption1` and `Assumption2` ($B$-misspecification),
  $$\limsup_{k \to \infty} \|p_k - \bar{p}\| = \frac{\sqrt{2}\,\eta L B}{1 - \varrho}.$$
- **Note**: Equality does not hold in general; only an upper bound holds (for instance, when $\mathcal{D}_{\mathrm{ms}} = \mathcal{D}$ with $B > 0$ slack in `Assumption2`, or when $p_0 = \bar{p}$, $\limsup_{k\to\infty} \|p_k - \bar{p}\| = 0$). Additionally, the $\sqrt{2}$ factor in Appendix C (Eqs. (39)–(40)) arises only from bounding primal and dual gradient errors separately; applying Kantorovich–Rubinstein duality directly to the jointly $L$-Lipschitz saddle gradient $\psi$ yields the sharper bound $\frac{\eta L B}{1 - \varrho}$ (which implies $\le \frac{\sqrt{2}\,\eta L B}{1 - \varrho}$ since $1 \le \sqrt{2}$).
- **Lean counterexample**: `Papers.arxiv_2403_03847.errata_th2_equality_counterexample` ([HumanAdaptedAlgorithm.lean](Papers/arxiv_2403_03847/HumanAdaptedAlgorithm.lean)) instantiates all hypotheses of Theorem 2 with $B = 1 > 0$, $\mu = L = \eta = 1$, $\varepsilon = 0$, $\varrho = 0$, and obtains $\limsup_{k \to \infty} \|p_k - \bar{p}\| = 0 < \frac{\sqrt{2}\,\eta L B}{1 - \varrho}$.
- **Formalization**: `ap3_misspecified_drift_le`, `ap3_one_step_contraction_le`, `ap3_one_step_contraction_le_sqrt2`, and `th2_misspecified_convergence` ([HumanAdaptedAlgorithm.lean](Papers/arxiv_2403_03847/HumanAdaptedAlgorithm.lean)) prove both the sharp $\le \frac{\eta L B}{1 - \varrho}$ and the paper's $\le \frac{\sqrt{2}\,\eta L B}{1 - \varrho}$ convergence guarantees (paired with nontrivial witness `th2_nontrivial_witness`).

## Source & Attribution

- **Title**: *Flexible Optimization for Cyber-Physical and Human Systems*
- **Author(s)**: Andrea Simonetto
- **Copyright**: Copyright © 2024 Andrea Simonetto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.03847 (`arXiv:2403.03847v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalization Scope

This directory formalizes Andrea Simonetto's *Flexible Optimization for Cyber-Physical and Human Systems* from `main-arXiv.tex` (`arXiv:2403.03847v1`, compiled lines 1–577 ending at `\end{document}`, together with the two-dimensional geometry of `Figures/setup.pdf`). Every mathematical definition, optimization formulation, example, lemma, proposition, theorem, and proof in the paper is formalized inside `namespace Papers.arxiv_2403_03847` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no external axiomatized megatheorems.

Scope and companion disclosures:

- **Statement discrepancies repaired**: Four minor statement discrepancies in `arXiv:2403.03847v1` (componentwise vs. joint Chernoff feasibility in Eq. (8); equality and $L^1$ deviation constant $\sqrt{2}$ in Eq. (16)/Theorem 1; equality vs. $1$-Lipschitz contraction in Eq. (19); and equality in Theorem 2) are refuted by explicit Lean counterexamples and proved in sharp amended form; see `## Formalization Notes`.
- **Empirical simulations in Section 5**: Section 5 (`NUMERICAL RESULTS`, Table 1, and `Figures/convergence-plots.pgf`) illustrates the algorithms numerically using randomly sampled parameters ($w_i \sim \mathcal{U}(0.1, 1)$, $x_{\mathrm{ref}} \sim \mathcal{N}(19.5, 1)$) and Monte Carlo averages over $50$ realizations. All mathematical models of Section 5 (`section5Cost`, `corridorDiffMatrix`, `section5TrueShift`, `section5MisspecMap`, `maxExpectedConstraintViolation`) and their analytical properties (strong convexity, row actions, hyperbox containment, supremum nonpositivity) are formalized in Lean, while the external random numerical simulation tables and plots themselves are empirical illustrations rather than formal theorems.

## Module Architecture

| Module | Paper Sections & Equations | Main Declarations |
|:--- |:--- |:--- |
| [Formulation.lean](Papers/arxiv_2403_03847/Formulation.lean) | Sec. 2–2.1 (Eqs. (1)–(5)) | `unitHyperbox`, `diagMul`, `diagMatrix`, `userChoiceBox`, `flexDomain`, `flexFeasibleSet`, `robustIneqSet`, `robustIneqSet_eq_flexFeasibleSet`, `linearFlexObj`, `phiFlexObj`, `strongConvexOn_phiFlexObj_quadPenalty` |
| [BuildingExample.lean](Papers/arxiv_2403_03847/BuildingExample.lean) | Ex. 1 (Eq. (6)), Sec. 3.1 (Eq. (11)), App. A (Eqs. (24)–(29)) | `buildingCost`, `strongConvexOn_buildingCost`, `buildingRobustSet`, `buildingReformulatedSet`, `ap1_affine_worst_case_iff`, `ap1_ball_worst_case_iff`, `isMinOn_buildingProblem_iff_exists_isMinOn_buildingReformulated`, `ex1_nontrivial_witness` |
| [ChanceConstraints.lean](Papers/arxiv_2403_03847/ChanceConstraints.lean) | Sec. 2.2 (Eqs. (7)–(10)), Sec. 3.2 | `indivChanceFeasibleSet`, `jointChanceFeasibleSet`, `chernoffConstraint`, `chernoffFeasibleSet`, `chernoffFeasibleSet_subset_indivChanceFeasibleSet`, `chernoffFeasibleSet_div_subset_jointChanceFeasibleSet`, `errata_eq7_joint_chernoff_counterexample`, `exists_nonconvex_chernoffFeasibleSet_decisionDependent`, `sSup_chernoffMinimaxPayoff_eq_of_mem`, `strongConvexOn_regChernoffSamplePayoff_y`, `strongConcaveOn_regChernoffSamplePayoff_lam` |
| [SaddleEquilibrium.lean](Papers/arxiv_2403_03847/SaddleEquilibrium.lean) | Sec. 3.2 (Eqs. (12)–(14), Assumption 1), App. B (Eq. (30)) | `expectedSaddlePayoff`, `IsFlexibleSaddleEquilibrium`, `Assumption1`, `nonempty_and_isCompact_equilibriumSet`, `equilibrium_iff_vi`, `existsUnique_equilibrium_of_assumption1`, `norm_equilibrium_sub_reference_saddle_le`, `detPrimalDualMap`, `detPrimalDualMap_fixed_iff_equilibrium`, `norm_detPrimalDualMap_sub_at_eqm_le`, `norm_detPrimalDualMap_shift_le` |
| [StochasticPrimalDual.lean](Papers/arxiv_2403_03847/StochasticPrimalDual.lean) | Sec. 3.2 (Eqs. (15)–(16), Theorem 1), App. B (Eqs. (31)–(36)) | `stochPrimalDualStep`, `IsStochPrimalDualIterates`, `StochasticGradDevBound`, `StochasticGradVarBound`, `ap2_three_term_triangle_bound`, `ap2_one_step_expectation_rec_of_devBound`, `ap2_one_step_expectation_rec_of_varBound`, `th1_stochastic_primal_dual_convergence_of_devBound`, `th1_stochastic_primal_dual_convergence_of_varBound`, `th1_nontrivial_stochastic_witness`, `errata_th1_equality_counterexample`, `errata_th1_sqrt2_counterexample` |
| [HumanAdaptedAlgorithm.lean](Papers/arxiv_2403_03847/HumanAdaptedAlgorithm.lean) | Sec. 4 (Eqs. (17)–(19), Assumption 2, Theorem 2), App. C (Eqs. (37)–(41)), Sec. 4.1 (Eq. (20)), Sec. 5 (Eqs. (21)–(23)) | `clampUnitInterval`, `clampUnitHyperbox`, `bestResponseShiftMeasure`, `wassersteinEDist_bestResponseShiftMeasure_le`, `errata_eq18_best_response_w1_equality_counterexample`, `Assumption2`, `modelPrimalDualStep`, `modelPrimalDualSeq`, `ap3_one_step_contraction_le`, `th2_misspecified_convergence`, `th2_nontrivial_witness`, `errata_th2_equality_counterexample`, `flexoGuardProject`, `flexoGuardProject_isMinOn_p4`, `flexoInnerRound`, `section5Cost`, `corridorDiffMatrix`, `section5TrueShift`, `section5MisspecMap`, `maxExpectedConstraintViolation` |

Root entry module: [Papers/arxiv_2403_03847.lean](Papers/arxiv_2403_03847/).

## Canonical Shared Foundations

The formalization builds directly on canonical shared carriers across `Mathlib`, `TauCeti`, and `PaperLib`:

- **Wasserstein optimal transport**: `TauCeti.MeasureTheory.OptimalTransport.Wasserstein.{Basic,Coupling,Pushforward}` (`TauCeti.wassersteinEDist`, couplings, pushforward estimates).
- **Performative optimization & saddle-point equilibria**: `PaperLib.Optimization.Performative.{Sensitivity,LinearDualSensitivity,SaddlePoint,PrimalDualContraction}` (`Performative.IsEpsilonSensitive`, Kantorovich–Rubinstein integral bounds, `Performative.IsPerformativeSaddleEquilibrium`, Wood–Dall'Anese existence/uniqueness, `Performative.performativeContractionFactor`, perturbed contraction `Filter.limsup` and `ProbabilityTheory.condDistrib` convergence), together with `PaperLib.Optimization.Minimax.SaddleOperator` and `PaperLib.Optimization.Compression.Cocoercive` (`Optimization.prodSetLp`, `Optimization.saddleGradOp`, `Optimization.isCompact_prodSetLp`, `Optimization.norm_saddleGradOp_sub_sq`).
- **Variational inequalities & chance constraints**: `PaperLib.Optimization.GameTheory.VariationalInequality` (`GameTheory.hilbertProjection`, `GameTheory.IsVariationalInequalitySol`, `GameTheory.IsStronglyMonotoneOperatorOn`), `PaperLib.Optimization.ChanceConstrained.Basic` (`ChanceConstrained.IsMeasureJCCFeasible`), and `PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm` (`ChanceConstrained.isGreatest_biaffineEval_over_lInfBall`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2403_03847
lake exe axioms --module Papers.arxiv_2403_03847
```
