# Formalization of `arXiv:2408.17387v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Jack M. Buckingham, Ivo Couckuyt, and Juergen Branke,
*Bayesian Optimization for Non-Convex Two-Stage Stochastic Optimization Problems* (`arXiv:2408.17387v2`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below concern the compiled LaTeX source `main.tex` of
Jack M. Buckingham, Ivo Couckuyt, and Juergen Branke,
*Bayesian Optimization for Non-Convex Two-Stage Stochastic Optimization Problems*
(`arXiv:2408.17387v2`, 2024).

### 1. Statement Discrepancies in Appendix E.2 (Optical Table ODE Solution)

In Appendix E.2 (*Analytical solution for the optical table test problem*), the differential
equation (Eq. 38, `eq:app-optical-table-ode`, L1720) for the vertical table displacement $y(t)$ is
$$m \ddot{y} + c \dot{y} + 4k y = c \dot{y}_f + 4k y_f + 4k\ell - g m$$
under simple harmonic floor forcing $y_f(t) = A \cos(\omega t + \phi_f)$ (Eq. 39,
`eq:app-optical-table-floorshm`, L1725).

1. **Equilibrium constant offset (Eq. 40, `eq:app-optical-table-solution`, L1729)**:
   The printed solution writes the constant offset as $\ell - \frac{g m}{2k}$. Substituting a
   constant $y_0$ with zero forcing ($A = 0$) into $4k y_0 = 4k \ell - g m$ gives
   $$y_0 = \ell - \frac{g m}{4k}.$$
   Counterexample formalized in
   [`opticalTable_source_offset_counterexample`](Papers/arxiv_2408_17387/OpticalTable.lean#L529): for $m = 220$, $c = 1$,
   $k = 1$, $\ell = 1$, $g = 9.81$, $A = 0$, the constant function $t \mapsto \ell - g m / (2k)$
   fails to satisfy Eq. 38. Theorem
   [`steadyState_eq_of_satisfiesOpticalTableODE`](Papers/arxiv_2408_17387/OpticalTable.lean#L326) proves the unique
   equilibrium offset is $\ell - g m / (4k)$, while the steady-state amplitude ratio Eq. 42
   (`eq:app-optical-table-ampratio`, L1743) is unaffected and holds verbatim.

2. **Characteristic roots and damping threshold (Eq. 41, `eq:app-optical-table-solution-transient`, L1732–1739)**:
   The printed transient formula writes the damping threshold and roots using $8km$ ($c^2 \gtrless
   8km$, $\alpha_{1,2} = \frac{-c \pm \sqrt{c^2 - 8km}}{2m}$, $\beta = \frac{\sqrt{8km -
   c^2}}{2m}$). The homogeneous equation corresponding to Eq. 38 is
   $$m \ddot{y}_c + c \dot{y}_c + 4k y_c = 0,$$
   whose characteristic polynomial $m r^2 + c r + 4k = 0$ has discriminant $c^2 - 16 k m$, giving
   critical-damping threshold $c^2 = 16 k m$, roots $\frac{-c \pm \sqrt{c^2 - 16km}}{2m}$, and
   damped natural frequency $\beta = \frac{\sqrt{16km - c^2}}{2m}$.
   Counterexample formalized in
   [`opticalTable_source_transient_counterexample`](Papers/arxiv_2408_17387/OpticalTable.lean#L548): with $m = 1$, $k = 1$,
   and $c = \sqrt{8}$ (satisfying $c^2 = 8km$), the printed critically damped ansatz
   $\exp(-c t / (2m))$ fails to satisfy the homogeneous ODE. Theorems
   `satisfiesOpticalTableHomogeneousODE_overdamped`,
   `satisfiesOpticalTableHomogeneousODE_criticallyDamped`, and
   `satisfiesOpticalTableHomogeneousODE_underdamped` formalize all three regimes around $16km$.

### 2. Proof-Step Notes in Appendix A

1. **Countable simple-policy approximation (Appendix A.4, proof of Prop. A.16 `thm:app-fbar-minus-mubar-const-simultaneous`, L1387–1402)**:
   - At L1387, the proof describes the set of Borel-measurable simple functions
     $g : \mathcal{U} \to \mathcal{Y} \cap \mathbb{Q}^{d_y}$ as countable. Without fixing a
     countable generating basis for the measurable sets, arbitrary Borel simple functions with
     finitely many rational values are uncountable (cardinality $2^{\mathfrak{c}}$ on $[0, 1]$),
     witnessed in [`uncountable_simple_borel_policies_unitInterval`](Papers/arxiv_2408_17387/NonVacuity.lean#L420) via the
     threshold indicators $u \mapsto \mathbf{1}_{u \le t}$ for $t \in [0, 1]$.
   - At L1387 and L1400, the proof writes $\mathcal{X} \cap \mathbb{Q}^{d_x}$ and
     $\mathcal{Y} \cap \mathbb{Q}^{d_y}$ as dense subsets of arbitrary compact subsets
     $\mathcal{X} \subseteq \mathbb{R}^{d_x}$ and $\mathcal{Y} \subseteq \mathbb{R}^{d_y}$; a
     general compact nonempty subset need not intersect $\mathbb{Q}$ (witnessed in
     [`exists_compact_nonempty_disjoint_rat`](Papers/arxiv_2408_17387/NonVacuity.lean#L444) by $\{\sqrt{2}\} \subset
     \mathbb{R}$).
   - Both steps hold unconditionally on arbitrary compact metric spaces $(X, Y, U)$ without altering
     the statement of Prop. A.16 (`thm:app-fbar-minus-mubar-const-simultaneous`): because compact
     metric spaces are separable and second-countable, one replaces $\mathcal{X} \cap \mathbb{Q}^{d_x}$
     by a countable dense subset $D_X \subseteq X$, $\mathcal{Y} \cap \mathbb{Q}^{d_y}$ by a
     countable dense subset $D_Y \subseteq Y$, and arbitrary Borel sets by finite unions/complements
     from a countable topological basis $\mathcal{B}$ of $U$ (formalized in
     `twoStageObj_eq_limitMean_add_const_ae_simultaneous` via the countable-basis simple-policy
     approximation in [`Consistency.lean`](Papers/arxiv_2408_17387/Consistency.lean#L713)).

2. **Strict vs. weak inequality in Eq. (26) (`eq:app-maximize-acqf`, L970) and Lemma A.7 (`thm:resid-uncert-well-def`, L1048, L1080)**:
   - Eq. (26) writes the approximate maximization condition with strict inequality
     $\alpha_{\mathrm{jKG}}^n(\tilde{x}^{n+1}) > \sup_{\tilde{x}'} \alpha_{\mathrm{jKG}}^n(\tilde{x}')
     - \eta^n$ for $\eta^n > 0$; the proof of Theorem A.10 (`thm:app-joint-kg-to-zero`) works verbatim
     under weak inequality $\ge$ with $\eta^n \to 0$, and the formalization states this slightly
     more general weak inequality.
   - In the proof of Lemma A.7 (`thm:resid-uncert-well-def`, L1080), the text writes $H^n > 0$
     after stating $0 \le H^n < \infty$ in the lemma statement (L1048); the non-strict bound
     $H^n \ge 0$ a.s. is what holds for all GPs (including constant GPs where $H^n = 0$).

3. **Typographical slips in Appendix A text (non-mathematical / statement-neutral)**:
   - Lemma A.3 (`thm:app-mubar-attains-bound`, L957) prints $\bar{\mu}^\infty$ instead of $\bar{\mu}^n$;
     `mubar_attains_bounds` proves the intended statement for every $\bar{\mu}^n$.
   - Theorem A.10 (`thm:app-joint-kg-to-zero`, L1116) prints $n \to 0$ instead of $n \to \infty$
     (and similarly L1277 prints $n \to 0$); formalized with `atTop` ($n \to \infty$).
   - Proof of Prop. A.16 (`thm:app-fbar-minus-mubar-const-simultaneous`, L1411) prints
     $\bar{\mu}^\infty(\mathbf{x}, \mathbf{g}^i)$ for
     $\bar{\mu}^\infty(\mathbf{x}^i, \mathbf{g}^i)$; formalized with $\mathbf{x}^i$.
   - Proof of Prop. A.14 (`thm:app-kbar-constant`, L1283) uses conditional-expectation formula
     (Eq. 2.38 of Rasmussen & Williams) and Theorem A.10 (`thm:app-joint-kg-to-zero`, which assumes
     an adaptive policy choosing near-maximizers $\tilde{x}^{n+1}$ of $\alpha_{\mathrm{jKG}}^n$).
     The formalization retains exact consistency across all hypotheses without hidden assumptions.

## Source & Attribution

- **Title**: *Bayesian Optimization for Non-Convex Two-Stage Stochastic Optimization Problems*
- **Author(s)**: Jack M. Buckingham, Ivo Couckuyt, Juergen Branke
- **Copyright**: Copyright © 2024 Jack M. Buckingham, Ivo Couckuyt, Juergen Branke (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.17387 (`arXiv:2408.17387v2`); arXiv stat.ML (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

- **Formalized results**: All mathematical definitions, lemmas, propositions, remarks, and theorems
  from Section 3 and Appendices A.1–A.4 (`thm:joint-kg-nonnegative` / Prop. 3.1,
  `thm:jointkg-consistency` / Theorem 3.2, Appendix A.1 Lemma A.1, `thm:app-fbar-attains-bound` /
  Lemma A.2, `thm:app-mubar-attains-bound` / Lemma A.3, `thm:app-jointkg-nonneg` / Prop. A.4,
  `defn:app-residual-uncert` / Def. A.5, `rmk:app-joint-kg-and-resudual-uncertainty` / Remark A.6,
  `thm:resid-uncert-well-def` / Lemma A.7, `rmk:nonneg-sup-mart` / Remark A.8,
  `thm:app-supf-finite-moments` / Lemma A.9, `thm:app-joint-kg-to-zero` / Theorem A.10,
  `thm:app-mu-k-uniform-convergence` / Prop. A.11, `thm:app-mubar-kbar-uniform-convergence` /
  Prop. A.12, `thm:app-supfbar-finite-expectation` / Lemma A.13, `thm:app-kbar-constant` /
  Prop. A.14, the Appendix A.4 Claim, `thm:app-fbar-minus-mubar-const-pointwise` / Prop. A.15,
  `thm:app-fbar-minus-mubar-const-simultaneous` / Prop. A.16, and `thm:app-jointkg-consistent` /
  Theorem A.17), together with the analytical ODE solution, steady-state amplitude ratio, and
  damped transient analysis for the optical table model in Appendix E.2 (`eq:app-optical-table-ode`
  through `eq:app-optical-table-ampratio`, Eq. 38–42).
- **Out of scope**: Empirical experiments, synthetic/benchmark plots, supply-chain simulation loops,
  heuristic acquisition-function approximations (`aKG`, two-step KG), and L-BFGS-B / SLSQP
  numerical solver timings (Sections 3.2–5 and Appendices B–D, E.3–E.4).
- **Canonical shared carriers**: Continuous Gaussian processes use `ProbabilityTheory.IsGaussianProcess`
  over compact nonempty metric spaces `X`, `Y`, `U` (`C(X × Y × U, ℝ)` with supremum norm),
  Banach-space conditional expectations and upward Lévy convergence (`MeasureTheory.condExp`,
  `MeasureTheory.tendsto_ae_condExp_banach`, `MeasureTheory.MemLp.tendsto_eLpNorm_condExp_banach`),
  measurable selection via `MeasureTheory.measurableSelection`, and conditional Gaussian independence
  results from `Mathlib`, `TauCeti`, and `PaperLib`.
- **Axioms**: Every theorem in `Papers.arxiv_2408_17387` and the supporting `PaperLib` modules
  uses strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero custom
  axioms or megatheorems are introduced.

## Module Inventory

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv-2408.17387.lean](Papers/arxiv_2408_17387/) | Umbrella re-exporting all 9 paper modules |
| [Model.lean](Papers/arxiv_2408_17387/Model.lean) | Two-stage objective `twoStageObj`, covariance `twoStageCov`, bi-level equivalence, KRN measurable selectors, sequential filtration `seqFiltration` |
| [KrigingKernel.lean](Papers/arxiv_2408_17387/KrigingKernel.lean) | `IsSymmetricPSD`, rank-1 kriging mean/covariance updates, reparameterization, and `krigingMean`/`krigingCov` |
| [GaussianConditioning.lean](Papers/arxiv_2408_17387/GaussianConditioning.lean) | `HasCondGaussianCharFun`, one-step noisy Gaussian conditioning, Banach conditional expectation extraction |
| [PosteriorProcess.lean](Papers/arxiv_2408_17387/PosteriorProcess.lean) | Inductive kriging posterior characterization and two-stage Fubini identities |
| [JointKG.lean](Papers/arxiv_2408_17387/JointKG.lean) | `jointKGDet`, `jointKG`, `twoStageCrossCov`, non-negativity, `residualUncertainty` supermartingale, a.s. uniform convergence to zero |
| [UniformConvergence.lean](Papers/arxiv_2408_17387/UniformConvergence.lean) | Continuous limit `limitMean`/`limitCov`, uniform a.s. and $L^p$ convergence, finite moments of $\sup_{x, g} \lvert \bar{f}(x, g) \rvert$ |
| [Consistency.lean](Papers/arxiv_2408_17387/Consistency.lean) | Advantage Markov tail bound, constancy of $\bar{k}^\infty$, simultaneous offset $\bar{f} - \bar{\mu}^\infty = c_2$, Theorem 3.2 / A.17 consistency (`jointKG_consistency_optRecommendation`) |
| [OpticalTable.lean](Papers/arxiv_2408_17387/OpticalTable.lean) | Optical table ODE, steady-state amplitude ratio, overdamped/critically damped/underdamped transients, Eq. (40)–(41) counterexamples |
| [NonVacuity.lean](Papers/arxiv_2408_17387/NonVacuity.lean) | Non-degenerate $[0, 1]^3$ witness jointly verifying Theorem 3.2 and all intermediate convergence theorems, plus policy witnesses |

### Supporting `PaperLib` Modules

| Module | Contents |
|:--- |:--- |
| [BanachLevyUpward.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Martingale/BanachLevyUpward.lean) | Almost-sure upward Lévy martingale convergence in real Banach spaces |
| [ContinuousGaussianMoments.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/StochasticProcess/ContinuousGaussianMoments.lean) | Measurability, $L^p$ integrability, and all polynomial moments of `‖f‖` for continuous-path Gaussian processes |

## Statement & Proof Summary

| Source reference (`main.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Eq. (1)–(3b) (L152–173) | `twoStageObj`, `twoStageBilevelOuter`, `twoStageMax`, `twoStageMax_eq_iSup_twoStageObj`, `twoStageObj_optDesign_optPolicy` | Exact equivalence of joint and bi-level formulations |
| Eq. (7), (9), (25) (L272–274, L292–305, L949–953) | `jointKG`, `jointKG_ae_eq_condExp` | Conditional-expectation and Gaussian integral representations coincide a.s. |
| Prop. 3.1 / Prop. A.4 (`thm:joint-kg-nonnegative` / `thm:app-jointkg-nonneg`, L309, L977) | `jointKG_nonneg`, `condExp_jointKG_nonneg_ae` | Both deterministic and conditional-expectation forms proved |
| Theorem 3.2 / Theorem A.17 (`thm:jointkg-consistency` / `thm:app-jointkg-consistent`, L325, L1427) | `jointKG_consistency_ae`, `jointKG_consistency_in_mean`, `jointKG_consistency_integral`, `jointKG_consistency_optRecommendation` | Proved under standard Lean axioms; noisy case $\sigma \ge 0$ unified |
| Lemma A.1 (Appendix A.1, unlabeled Lemma, L890) | `condExp_twoStageObj_eq`, `condExp_twoStageCov_eq` | Two-stage Fubini identities via continuous linear maps on $C(X \times Y \times U, \mathbb{R})$ |
| Lemma A.2 (`thm:app-fbar-attains-bound`, L919) | `fbar_attains_bounds` | Attained by measurable selectors via Kuratowski–Ryll-Nardzewski |
| Lemma A.3 (`thm:app-mubar-attains-bound`, L955) | `mubar_attains_bounds` | Adapted $\mathcal{F}_n$-measurable selectors |
| Def. A.5 (`defn:app-residual-uncert`, L1026), Remarks A.6, A.8 (`rmk:app-joint-kg-and-resudual-uncertainty`, `rmk:nonneg-sup-mart`, L1034, L1084), Lemma A.7 (`thm:resid-uncert-well-def`, L1046) | `residualUncertainty`, `jointKG_xDesign_ae_eq_residualUncertainty_sub_condExp`, `supermartingale_residualUncertainty`, `residualUncertainty_nonneg_ae`, `integrable_residualUncertainty` | Residual uncertainty is non-negative, integrable, and a supermartingale |
| Lemma A.9 (`thm:app-supf-finite-moments`, L1088) | `integrable_iSup_abs_rpow_of_isGaussianProcess`, `lintegral_iSup_abs_rpow_lt_top` | Proved via Fernique's theorem in `ContinuousGaussianMoments.lean` |
| Theorem A.10 (`thm:app-joint-kg-to-zero`, L1113) | `tendsto_ae_iSup_jointKG_zero`, `prob_tendsto_iSup_jointKG_zero` | Almost-sure uniform convergence of joint KG to zero |
| Prop. A.11 (`thm:app-mu-k-uniform-convergence`, L1168) | `tendsto_ae_krigingMean_limitMean`, `tendsto_eLpNorm_krigingMean_limitMean`, `tendsto_ae_krigingCov_limitCov`, `tendsto_eLpNorm_krigingCov_limitCov` | Banach upward Lévy convergence in $C(X \times Y \times U, \mathbb{R})$ and $C((X \times Y \times U)^2, \mathbb{R})$ |
| Prop. A.12 (`thm:app-mubar-kbar-uniform-convergence`, L1193), Lemma A.13 (`thm:app-supfbar-finite-expectation`, L1214) | `tendsto_ae_iSup_abs_twoStageObj_krigingMean`, `tendsto_eLpNorm_iSup_abs_twoStageObj_krigingMean`, `tendsto_ae_iSup_abs_twoStageCov_krigingCov`, `tendsto_eLpNorm_iSup_abs_twoStageCov_krigingCov`, `integrable_iSup_abs_twoStageObj_rpow` | Uniform convergence and finite moments for the two-stage functionals |
| Prop. A.14 (`thm:app-kbar-constant`, L1240), Claim (L1258) | `claim_advantage_tail_bound`, `twoStageCov_limitCov_eq_const_ae_simultaneous`, `exists_limitCov_const` | Simultaneous a.s. constancy of limiting covariance kernel |
| Props. A.15–A.16 (`thm:app-fbar-minus-mubar-const-pointwise`, `thm:app-fbar-minus-mubar-const-simultaneous`, L1347, L1375) | `twoStageObj_eq_limitMean_add_const_ae`, `exists_limitMean_offset_pointwise`, `twoStageObj_eq_limitMean_add_const_ae_simultaneous`, `exists_limitMean_offset_simultaneous` | Pointwise and simultaneous constant offset $\bar{f} = \bar{\mu}^\infty + c_2$ |
| Appendix E.2 Eq. (38)–(42) (`eq:app-optical-table-ode` through `eq:app-optical-table-ampratio`, L1719–1744) | `SatisfiesOpticalTableODE`, `steadyState_eq_of_satisfiesOpticalTableODE`, `satisfiesOpticalTableHomogeneousODE_*` | Exact constant offset $\ell - g m / (4k)$ and critical-damping threshold $c^2 = 16km$ (see `## Formalization Notes`) |

## Building

```bash
lake build
```
