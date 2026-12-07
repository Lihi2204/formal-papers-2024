# Formalization of arXiv:2409.09087v1 (*KKT-Informed Neural Network*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Carmine Delle Femine, *KKT-Informed Neural Network: A Parallel Solver for Parametric Convex Optimization Problems*, covering Sections 2–4 of the preprint (`arXiv:2409.09087v1`).

## Formalization Notes

Source: `Preprint.tex` (*"KKT-Informed Neural Network: A Parallel Solver for Parametric Convex Optimization Problems"*, Carmine Delle Femine, `arXiv:2409.09087v1`).

Two statement discrepancies in Section 4 of `arXiv:2409.09087v1` are accompanied below by compiled Lean 4 counterexamples satisfying all standing assumptions of the paper, together with amended formulations. Non-breaking typographical or notational points are recorded separately in [Minor Notation & Exposition Notes](#minor-notation--exposition-notes).

---

### Note 1 — Sign Typo in Row 7 of the Standard-Form Constraint Matrix $G$

1. **Source location**: `Preprint.tex` (`arXiv:2409.09087v1`), Section 4.1, matrix display for $G$ (lines 402–407):
   $$G = \begin{pmatrix}
   -1 & 1 & 1 & 0 & 0 & -\tau_g^{(1)} & \tau_g^{(2)} \\
   0 & 0 & 0 & -1 & 1 & 1 & 1
   \end{pmatrix}^T, \qquad
   h = \begin{pmatrix}
   0 & \overline{P}_g & P_{g,t}^{\mathrm{(max)}} & \overline{Q}_g & \overline{Q}_g & \rho_g^{(1)} & -\rho_g^{(2)}
   \end{pmatrix}^T.$$
2. **Mathematical discrepancy & counterexample**:
   - The lower reactive capability bound in Eq. (330) is $Q \ge \tau_g^{(2)} P + \rho_g^{(2)}$, which in standard $G x - h \le 0$ form rearranges to $\tau_g^{(2)} P - Q - (-\rho_g^{(2)}) \le 0$. Thus column 7 of $G^T$ should have second-row entry $-1$ rather than $+1$.
   - Because $\tau_g^{(2)} = -\tau_g^{(1)}$ and $\rho_g^{(2)} = -\rho_g^{(1)}$, writing $+1$ makes row 7 equal to $-\tau_g^{(1)} P + Q - \rho_g^{(1)} \le 0$, which duplicates row 6 identically (`Papers.arxiv_2409_09087.erratum1_literalGeneratorG_row6_eq_row5`) and leaves the lower sloped face completely unconstrained.
   - **Standing-assumption-compliant witness**: on the first Gym-ANM validation generator from Section 4.2.2 (`gp = generator1Params (3 / 10)` with $(\overline{P}_g, P_g^+, \overline{Q}_g, Q_g^+, P_{g,t}^{\mathrm{(max)}}) = (0.3, 0.2, 0.3, 0.15, 0.3)$, satisfying `gp.HasPosMaxPower` and `InTrainingSupport`), the point $x = (0.3, -0.25)$ satisfies every row of `literalGeneratorG gp *ᵥ x - generatorH gp ≤ 0` while violating $Q \ge \tau_g^{(2)} P + \rho_g^{(2)} = \frac{3}{2}(0.3) - 0.6 = -0.15$, so the literal polyhedron does not equal $\mathcal{D}$. More generally, whenever $Q_g^+ < \overline{Q}_g$ and $P_g^+ < P_{g,t}^{\mathrm{(max)}}$, the corner $(P_{g,t}^{\mathrm{(max)}}, -\overline{Q}_g)$ separates the two sets.
3. **Compiled Lean counterexamples** (`Papers/arxiv_2409_09087/GeneratorPolyhedron.lean`):
   - `Papers.arxiv_2409_09087.literalGeneratorG`
   - `Papers.arxiv_2409_09087.literalPolyhedron`
   - `Papers.arxiv_2409_09087.erratum1_literalGeneratorG_row6_eq_row5`
   - `Papers.arxiv_2409_09087.literalPolyhedron_eq`
   - `Papers.arxiv_2409_09087.erratum1_literalPolyhedron_ne_generatorFeasibleSet_gen1`
   - `Papers.arxiv_2409_09087.erratum1_literalPolyhedron_ne_generatorFeasibleSet_of_lt`
4. **Repaired Lean definitions & theorems** (`Papers/arxiv_2409_09087/GeneratorPolyhedron.lean`):
   - `Papers.arxiv_2409_09087.generatorG` (setting entry `(6, 1)` to `-1`)
   - `Papers.arxiv_2409_09087.repairedPolyhedron`
   - `Papers.arxiv_2409_09087.repairedPolyhedron_eq_generatorFeasibleSet` and `Papers.arxiv_2409_09087.repairedPolyhedron_eq_generatorFeasibleSet_of_isValid` (proving `repairedPolyhedron gp = generatorFeasibleSet gp` for all valid generator parameters).

---

### Note 2 — Complementarity Equation and Stationarity Sign in the Case-Study KKT System and Loss

1. **Source location**: `Preprint.tex` (`arXiv:2409.09087v1`), Section 4.1 (Problem description, lines 415–420) and Section 4.2 (Experimental results, lines 463–467):
   - Lines 418–419: $G^T \lambda^* = 0$ and $(a - x^*) + G^T \lambda^* = 0$.
   - Lines 464, 466: $\mathcal{L}_S^{(i)} = \|(a^{(i)} - \hat{x}^{(i)}) + G^{(i)T} \hat{\lambda}^{(i)}\|_2$ and $\mathcal{L}_C^{(i)} = \|G^{(i)T} \hat{\lambda}^{(i)}\|_2$.
2. **Mathematical discrepancy & counterexample**:
   - **Complementarity ($G^T \lambda^* = 0$ vs. $\lambda_j^* (G x^* - h)_j = 0$)**: Section 2 (Eq. 255) correctly states complementary slackness as $\lambda_j^* g_j(x^*, \theta) = 0$. In Section 4.1 line 418, $G^T \lambda^* = 0$ was written instead, and propagated into $\mathcal{L}_C^{(i)} = \|G^{(i)T} \hat{\lambda}^{(i)}\|_2$ in line 466. Substituting $G^T \lambda^* = 0$ into line 419 forces $a - x^* = 0$, i.e. $x^* = a$ unconditionally (`Papers.arxiv_2409_09087.erratum2_isLiteralCaseStudyKKT_eq_setpoint`).
   - Whenever the desired setpoint $a$ lies outside $\mathcal{D}$, no pair $(x^*, \lambda^*)$ can satisfy both feasibility and the literal KKT system (for either `literalGeneratorG` or the repaired `generatorG`). Even stronger, on the first Gym-ANM validation generator `gp = generator1Params (3 / 10)` with $a = (0.8, 0)$ (in the training support $[0, 1] \times [-1, 1]$ of Eqs. 445–446), every prediction $(\hat{x}, \hat{\lambda}) \in \mathbb{R}^2 \times \mathbb{R}^7$ satisfies
     $$\mathcal{L}_{S,\mathrm{lit}}^{(i)} + \mathcal{L}_{I,\mathrm{lit}}^{(i)} + \mathcal{L}_{C,\mathrm{lit}}^{(i)} \ge \frac{1}{2},$$
     so the literal 3-term batch loss never vanishes on any batch containing that parameter vector.
   - **Stationarity sign ($a - x^*$ vs. $x^* - a$)**: For $f(x) = \frac{1}{2}\|a - x\|_2^2$, the gradient is $\nabla_x f(x) = x - a$ (`Papers.arxiv_2409_09087.gradient_setpointObj`), so Section 2's stationarity equation $\nabla_x f(x^*) + G^T \lambda^* = 0$ specializes to $(x^* - a) + G^T \lambda^* = 0$, not $(a - x^*) + G^T \lambda^* = 0$. On the same Generator 1 instance $a = (0.8, 0)$, the unique optimal projection is $x^* = (0.3, 0)$, at which $(a - x^*) + G^T \lambda^* = 0$ requires $(G^T \lambda^*)_0 = -0.5$ whereas the active-row multiplier at row 2 ($P \le P_{g,t}^{\mathrm{(max)}}$) contributes $+\lambda_2 \ge 0$ (`Papers.arxiv_2409_09087.erratum2_flipped_stationarity_sign_fails_gen1`).
3. **Compiled Lean counterexamples** (`Papers/arxiv_2409_09087/CaseStudyOptimality.lean`):
   - `Papers.arxiv_2409_09087.IsLiteralCaseStudyKKT`, `Papers.arxiv_2409_09087.literalCaseStationarityLoss`, `Papers.arxiv_2409_09087.literalCaseIneqLoss`, `Papers.arxiv_2409_09087.literalCaseCompLoss`, `Papers.arxiv_2409_09087.literalCaseBatchLoss`
   - `Papers.arxiv_2409_09087.erratum2_isLiteralCaseStudyKKT_eq_setpoint`
   - `Papers.arxiv_2409_09087.erratum2_not_exists_isLiteralCaseStudyKKT_gen1`
   - `Papers.arxiv_2409_09087.erratum2_literalCaseBatchLoss_floor_gen1`
   - `Papers.arxiv_2409_09087.erratum2_flipped_stationarity_sign_fails_gen1`
4. **Repaired Lean definitions & theorems** (`Papers/arxiv_2409_09087/CaseStudyOptimality.lean` and `KINNLoss.lean`):
   - `Papers.arxiv_2409_09087.IsCaseStudyKKT`, `Papers.arxiv_2409_09087.caseStationarityLoss`, `Papers.arxiv_2409_09087.caseIneqLoss`, `Papers.arxiv_2409_09087.caseCompLoss`, `Papers.arxiv_2409_09087.caseBatchLoss`, `Papers.arxiv_2409_09087.resKinnCaseBatchLoss`
   - `Papers.arxiv_2409_09087.eq_optimalSetpoint_iff_exists_isCaseStudyKKT`
   - `Papers.arxiv_2409_09087.caseBatchLoss_eq_zero_iff` and `Papers.arxiv_2409_09087.resKinnCaseBatchLoss_eq_zero_iff`
   - `Papers.arxiv_2409_09087.generatorProgram` and `Papers.arxiv_2409_09087.stationarityResidualVec_generatorProgram` (deriving $(x - a) + G^T \lambda$ automatically from Section 2's general parametric KKT framework).

---

### Minor Notation & Exposition Notes

These minor notational and domain choices in `arXiv:2409.09087v1` do not affect mathematical soundness once resolved consistently:

- **Nonnegative matrix notation (Section 3, line 278; Section 4.2, line 434)**: the manuscript typesets $\mathbb{R}^{0^{B \times m}}_+$ and $\mathbb{R}_+^{0^{B \times 7}}$ for entrywise nonnegative matrices $(\mathbb{R}_0^+)^{B \times m}$ (consistent with $\mathbb{R}_0^+ = [0, \infty)$ at line 321), formalized as `0 ≤ M.batchLambda Θ i j`.
- **Uniform-average UPGrad normalization (Section 3, lines 304–306)**: `upgradAggregator` / `upgradUpdateDir` (`ArchitectureAndTraining.lean`) rescales `Multiobjective.upgradMatrixAggregator` (`Multiobjective.upgradDir`, the unnormalized sum $\sum_c \Pi_K(g_c)$) by $1 / r$ (`0` when $r = 0$), matching Quinton & Rey's (2024) uniform-average aggregator $\mathcal{A}_{\mathrm{UPGrad}}(\mathcal{J}) = \frac{1}{r} \sum_{c=1}^r \Pi_{K(\mathcal{J})}(g_c)$.
- **Shared symbol $\mathcal{D}$ for domain vs. feasible set (lines 242 vs. 319, 330)**: Section 2 denotes the objective/constraint domain by $\mathcal{D} = \bigcap_i \mathcal{D}_{g_i} \cap \mathcal{D}_f \subseteq \mathbb{R}^n \times \mathbb{R}^k$ (sliced at $\theta$ as `domainSlice` in `ParametricKKT.lean`), whereas Section 4.1 reuses $\mathcal{D}$ for the generator feasible set `generatorFeasibleSet` in $\mathbb{R}^2$ and line 465 omits the batch superscript on $\hat{x}$.
- **Strict threshold domain $0 < P_g^+ < \overline{P}_g$ (Section 4.1, line 322 vs. lines 336, 338)**: line 322 writes $P_g^+ \in ]0, \overline{P}_g]$, whereas the slope formulas $\tau^{(1)}_g = (Q_g^+ - \overline{Q}_g) / (\overline{P}_g - P_g^+)$ and $\tau^{(2)}_g = (\overline{Q}_g - Q_g^+) / (\overline{P}_g - P_g^+)$ in lines 336 and 338 divide by $\overline{P}_g - P_g^+$. `GeneratorParams.IsValid` and `InTrainingSupport` enforce $0 < P_g^+ < \overline{P}_g$ so that $\overline{P}_g - P_g^+ > 0$ and division by zero is avoided.
- **Dual-branch output of the case-study KINN (line 428)**: since Section 4 has no equality constraints ($p = 0$), line 428 writes $[\hat{X}, \hat{\Lambda}] = \mathrm{KINN}(\Theta)$ without $\hat{N}$ and line 458 uses a 3-component vector loss $(\mathcal{L}_S, \mathcal{L}_I, \mathcal{L}_C)$ (`CaseStudyResKINN` / `caseBatchLoss` in `CaseStudyOptimality.lean`, matching `generatorProgram` at $p = 0$ where $\mathcal{L}_E = 0$ identically in `KINNLoss.lean`).
- **Residual input projection (lines 437–439)**: lines 437–439 specify three hidden layers of width $512$ with LeakyReLU ($0.01$) and skip connections around each hidden layer; `ResMLP` makes explicit the linear/affine input stem mapping $\mathbb{R}^7 \to \mathbb{R}^{512}$ before the three $512 \to 512$ skip-connected hidden layers and the $512 \to 9$ output head (`796,681` parameters).
- **Early-stopping patience vs. reported training steps (lines 473–478)**: training stopped after $3583$ steps while patience is specified as $5000$ steps; `not_triggersEarlyStopping_at_paperTrainSteps` confirms that no-progress patience $5000$ cannot trigger before step $5000$.
- **Table 1 residual vs. literal complementarity (Table 1, line 495)**: Table 1 reports final values $\mathcal{L}_S = 0.3519$, $\mathcal{L}_I = 0.0020$, $\mathcal{L}_C = 0.0000$; `norm_sub_optimalSetpoint_le_of_caseCompLoss_eq_zero` proves that under the repaired complementarity condition $\mathcal{L}_C = 0$ and feasibility, the primal projection error is bounded directly by the stationarity residual norm $\mathcal{L}_S$.
- **Coordinatewise vs. scalar $R^2$ (Section 4.2.2, Table 2, line 550)**: `validationR2 : Fin 2 → ℝ` gives per-coordinate $R^2$ (`Statistics.vecVAF`) for active and reactive power, while `scalarValidationR2 : ℝ` takes their uniform average `(validationR2 0 + validationR2 1) / 2` (matching `validationMAE`) to match Table 2's scalar $R^2$.
- **Empty-batch (`B = 0`) totalization guards**: `kinnVectorLoss_eq_zero_iff_forall_isKKTAt`, `kinnNetworkLoss_eq_zero_iff_forall_isKKTAt`, `caseBatchLoss_eq_zero_iff`, `resKinnCaseBatchLoss_eq_zero_iff`, and `resKinnValidationMAE_le_caseBatchLoss_zero` carry `[NeZero B]` because batch averages divide by `B`; boundary lemmas `kinnVectorLoss_batch_zero`, `kinnNetworkLoss_batch_zero`, and `validationMAE_eq_zero_iff` note Lean's totalized `0 / 0 = 0` evaluation when `B = 0`.

## Source & Attribution

- **Title**: *KKT-Informed Neural Network: A Parallel Solver for Parametric Convex Optimization Problems*
- **Author / Creator**: Carmine Delle Femine (Department of Data Intelligence for Energy and Industrial Processes, Vicomtech Foundation, Donostia-San Sebastián, 20009; `cdellefemine@vicomtech.org`)
- **Copyright**: Copyright © 2024 Carmine Delle Femine, retained by the original author under the Creative Commons license.
- **Source**: [`https://arxiv.org/abs/2409.09087`](https://arxiv.org/abs/2409.09087) (`arXiv:2409.09087v1`, submitted September 11, 2024; source files in the source archive)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is without warranties of any kind (see Section 5 of the [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2409_09087/*.lean`) and [`README.md`](README.md) are an AI-generated formalization adapted from `arXiv:2409.09087v1`, translating the mathematical definitions, optimality statements, neural architectures, loss functionals, and proofs into Lean 4 (including explicit errata disproofs and repaired statements documented in `## Formalization Notes`). No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

- **Modules**: Five submodules under `Papers.arxiv_2409_09087.*` ([`Papers/arxiv_2409_09087/`](Papers/arxiv_2409_09087/))
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`; no extra axioms or conditional conjectures).
- **Formalized scope**: All mathematical definitions, parametric convex KKT optimality theory (Section 2), KINN feedforward and residual LeakyReLU architectures, Jacobian descent with $\mathcal{A}_{\mathrm{UPGrad}}$, 4-term and 3-term KKT training losses, exponentially scheduled Adam and patience-based early stopping, the renewable generator capability polyhedron and Gym-ANM validation profiles, strong-convexity projection error bounds, and MAE / $R^2$ validation guarantees (Sections 3–4) are formalized completely. Empirical PyTorch / Apple M2 Pro training curves, runtime timings, and Monte Carlo sample realizations (`0.3519`, `0.0020`, `0.0000`, `MAE = 0.0056 p.u.`, `R² = 0.9972`, `2.35 s` vs `0.06 s`) are experimental outputs and are out of scope for formal proof.

## Reusable Theory Built

- `PaperLib.Optimization.NonlinearProgramming.ConvexSlater` — First-order differentiable convex subgradient inequalities, quantitative primal-dual suboptimality certificates, Hilbert convex KKT sufficiency, and Boyd–Vandenberghe convex KKT necessity and equivalence under Slater's condition without equality rank hypotheses (`Optimization.exists_isStdKKT_of_isMinOn_of_hasStdSlater`, `Optimization.isMinOn_stdConvexFeasibleSet_iff_exists_isStdKKT`).
- `PaperLib.Optimization.Multiobjective.JacobianDescent` — Non-conflicting dual cones, Hilbert cone-projection identities, Quinton–Rey UPGrad aggregated descent directions, componentwise norm-squared descent bounds, exact dominance-free vanishing characterization, smooth quadratic decrease, and MGDA stall separation witnesses (`Multiobjective.upgradDir`, `Multiobjective.norm_upgradComponent_sq_le_inner_upgradDir`, `Multiobjective.upgradDir_eq_zero_iff_no_dominating_dir`).

## Module Inventory

| Module | Lines | Summary |
|:--- | ---: |:--- |
| [`ParametricKKT.lean`](Papers/arxiv_2409_09087/ParametricKKT.lean) | 913 | Standard-form parametric convex programs, KKT sufficiency/necessity under Slater, suboptimality bounds, coupled nonlinear witness |
| [`ArchitectureAndTraining.lean`](Papers/arxiv_2409_09087/ArchitectureAndTraining.lean) | 1,010 | ReLU-headed `KINNNetwork`, `lossJacobian` / uniform-average UPGrad updates, LeakyReLU(`0.01`) `ResMLP` / `ResKINN` / `CaseStudyResKINN`, scheduled Adam, early stopping |
| [`GeneratorPolyhedron.lean`](Papers/arxiv_2409_09087/GeneratorPolyhedron.lean) | 937 | Generator capability polyhedron, Slater point, Euclidean projection `optimalSetpoint`, $G, h$ matrices, Gym-ANM profiles, Note 1 disproofs |
| [`KINNLoss.lean`](Papers/arxiv_2409_09087/KINNLoss.lean) | 938 | Sample-level and 4-term batch KKT losses, KKT/optimality equivalences, Slater batch attainment, `generatorProgram`, zero-loss network witnesses |
| [`CaseStudyOptimality.lean`](Papers/arxiv_2409_09087/CaseStudyOptimality.lean) | 1,058 | Literal vs. amended case-study KKT and 3-term losses, Note 2 disproofs and residual floor, Gym-ANM benchmarks, projection error bounds, `MAE` / $R^2$ |

## Source-to-Lean Correspondence

| Source Location (`Preprint.tex`, `arXiv:2409.09087v1`) | Mathematical Content | Lean Module & Key Declarations (`Papers.arxiv_2409_09087.*`) |
|:--- |:--- |:--- |
| Sec. 2 (Background, L222–243) | Standard-form parametric convex program, domain $\mathcal{D}$, feasibility, optimality | `ParametricKKT.lean`: `ParametricConvexProgram`, `domainSlice`, `ofUniv`, `IsFeasibleAt`, `feasibleSetAt`, `IsOptimalAt` |
| Sec. 2 (Background, L245–257) | Slater's condition, KKT conditions, KKT optimality equivalence | `ParametricKKT.lean`: `HasSlaterAt`, `IsKKTAt`, `IsKKTAt.isOptimalAt`, `exists_isKKTAt_of_isOptimalAt`, `isOptimalAt_iff_exists_isKKTAt`, `cost_sub_le_of_dual_nonneg`, `coupledParametricWitness` |
| Sec. 3 (Proposed method, L268–280) | Batched KINN MLP with ReLU branch on $\hat{\Lambda}$ | `ArchitectureAndTraining.lean`: `reluScalar`, `splitKINNHead`, `KINNNetwork`, `evalPrimal`, `evalLambda`, `evalNu`, `batchPrimal`, `batchLambda`, `batchNu`, `evalLambda_nonneg`, `batchLambda_nonneg`, `exists_multiLayer_kinnNetwork_pos_lambda` |
| Sec. 3 (Proposed method, L282–296) | 4-term vector-valued KKT loss $\mathcal{L}$ ($\mathcal{L}_S, \mathcal{L}_I, \mathcal{L}_E, \mathcal{L}_C$) | `KINNLoss.lean`: `stationarityResidualVec`, `stationarityLoss`, `ineqLoss`, `eqLoss`, `compLoss`, `sampleLosses_eq_zero_iff_isKKTAt`, `cost_sub_le_of_sampleLosses`, `kinnVectorLoss`, `kinnNetworkLoss`, `kinnNetworkLoss_eq_zero_iff_forall_isKKTAt`, `forall_isOptimalAt_of_kinnNetworkLoss_eq_zero`, `exists_dual_batches_kinnVectorLoss_eq_zero` |
| Sec. 3 (Proposed method, L298–306) | Jacobian matrix $\mathcal{J}$ and UPGrad Jacobian descent update | `ArchitectureAndTraining.lean`: `lossJacobian`, `upgradAggregator`, `upgradUpdateDir`, `jacobianDescentStep`, `inner_gradient_upgradUpdateDir_nonneg`, `upgradUpdateDir_eq_zero_iff`, `exists_jacobianDescentStep_strict_descent`, `kinnFourTermUpgradVsMgda_witness` |
| Sec. 4.1 (Problem description, L319–401) | Renewable generator parameters, capability slopes/polyhedron $\mathcal{D}$, setpoint projection | `GeneratorPolyhedron.lean`: `GeneratorParams`, `IsValid`, `HasPosMaxPower`, `tau1`, `rho1`, `tau2`, `rho2`, `fig1GeneratorParams`, `generatorFeasibleSet`, `generatorSlaterPoint`, `setpointObj`, `optimalSetpoint`, `eq_optimalSetpoint_iff_isMinOn`, `lipschitzWith_one_optimalSetpoint` |
| Sec. 4.1 (Problem description, L402–414) | Standard-form polyhedral matrices $G, h$ and row-7 sign discrepancy (Note 1) | `GeneratorPolyhedron.lean`: `literalGeneratorG`, `generatorG`, `generatorH`, `repairedPolyhedron_eq_generatorFeasibleSet`, `erratum1_literalGeneratorG_row6_eq_row5`, `erratum1_literalPolyhedron_ne_generatorFeasibleSet_gen1` |
| Sec. 4.1 & 4.2 (Problem description & Experimental results, L415–420, 454–467) | Case-study KKT system, 3-term loss, Note 2 disproofs & repaired KKT equivalence | `CaseStudyOptimality.lean`: `IsLiteralCaseStudyKKT`, `literalCaseBatchLoss`, `IsCaseStudyKKT`, `caseBatchLoss`, `resKinnCaseBatchLoss`, `eq_optimalSetpoint_iff_exists_isCaseStudyKKT`, `resKinnCaseBatchLoss_eq_zero_iff`, `erratum2_isLiteralCaseStudyKKT_eq_setpoint`, `erratum2_not_exists_isLiteralCaseStudyKKT_gen1`, `erratum2_flipped_stationarity_sign_fails_gen1`; `KINNLoss.lean`: `generatorProgram`, `exists_kinnNetwork_zero_loss_generatorProgram` |
| Sec. 4.2 (Experimental results, L427–452) | Case-study 3-hidden-layer residual LeakyReLU(`0.01`) MLP and parameter sampling support | `ArchitectureAndTraining.lean`: `leakyRelu`, `paperLeakySlope`, `skipEval`, `ResMLP`, `ResKINN`, `CaseStudyResKINN`, `caseStudyResKINN_paramCount`, `exists_caseStudyResKINN_pos_lambda`; `GeneratorPolyhedron.lean`: `setpointOfTheta`, `generatorParamsOfTheta`, `InTrainingSupport`, `isValid_generatorParamsOfTheta` |
| Sec. 4.2.1 (Training, L469–496) | Adam with exponential scheduler ($\gamma = 0.99986$), patience `5000` vs `3583` steps, residual-error bound | `ArchitectureAndTraining.lean`: `expScheduledLr`, `scheduledAdamParams`, `paperScheduledAdamParams`, `TriggersEarlyStopping`, `not_triggersEarlyStopping_at_paperTrainSteps`; `CaseStudyOptimality.lean`: `norm_sub_optimalSetpoint_sq_le`, `norm_sub_optimalSetpoint_le_of_caseCompLoss_eq_zero` |
| Sec. 4.2.2 (Evaluation, L520–551) | Gym-ANM validation generators, closed-form benchmarks, MAE & $R^2$ metrics | `GeneratorPolyhedron.lean`: `generator1Params`, `generator2Params`; `CaseStudyOptimality.lean`: `gen1_interior_benchmark`, `gen1_active_pMax_benchmark`, `gen2_active_sloped_face_benchmark`, `coordValidationMAE`, `validationMAE`, `validationR2`, `scalarValidationR2`, `validationMAE_le_caseBatchLoss_zero`, `validationMetrics_gen1_gen2_witness`, `scalarValidationR2_gen1_gen2_witness` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build Papers.arxiv_2409_09087.ParametricKKT Papers.arxiv_2409_09087.ArchitectureAndTraining Papers.arxiv_2409_09087.GeneratorPolyhedron Papers.arxiv_2409_09087.KINNLoss Papers.arxiv_2409_09087.CaseStudyOptimality
lake exe module-system Papers.arxiv_2409_09087.ParametricKKT Papers.arxiv_2409_09087.ArchitectureAndTraining Papers.arxiv_2409_09087.GeneratorPolyhedron Papers.arxiv_2409_09087.KINNLoss Papers.arxiv_2409_09087.CaseStudyOptimality
lake exe axioms --module Papers.arxiv_2409_09087.CaseStudyOptimality
lake exe axioms --module Papers.arxiv_2409_09087.KINNLoss
```
