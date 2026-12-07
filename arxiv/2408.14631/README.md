# Travelling Waves in a Dispersion-Saturating Diffusion Equation (`arXiv:2408.14631`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Gnord Maypaokha, Nabil Bedjaoui, Joaquim M. C. Correia, and
Michael Grinfeld, *"Travelling waves in a dispersion--saturating diffusion equation"*
(`arXiv:2408.14631`, compiled source: `MBCG.tex`), inside
`namespace Papers.arxiv_2408_14631`.

## Source & Attribution

- **Title**: *Travelling waves in a dispersion-saturating diffusion equation*
- **Author(s)**: Gnord Maypaokha, Nabil Bedjaoui, Joaquim M. C. Correia, Michael Grinfeld
- **Copyright**: Copyright © 2024 Gnord Maypaokha, Nabil Bedjaoui, Joaquim M. C. Correia, Michael Grinfeld (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.14631 (`arXiv:2408.14631v2`); arXiv math.AP
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every module compiles with zero `sorry`s strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms. All compiled definitions, lemmas,
propositions, theorems, corollaries, and appendices of `MBCG.tex` are formalized rigorously,
including ODE phase-plane dynamics built directly on the shared `PaperLib.Analysis.ODE`
library (`AutonomousFlow`, `LocalDependence`, `PlanarNodeDichotomy`, `PlanarSeparatrix`,
`PlanarSaddleManifold`):

- Three minor quantitative statement omissions in the source preprint are logged with formal
  counterexamples and sharp repaired theorems in [Formalization Notes](#formalization-notes): `\alpha = 0` in
  Lemma `\ref{nlinLess}`, the factor `S` in the large-`\alpha` asymptotic of `H(\alpha)`, and the
  factor `-g'(u_+)` in the Appendix `\ref{epst}` lower bound on `\delta_\alpha`.
- The PDE Cauchy entropy-convergence conjecture (`MBCG.tex:1487-1493`) is stated openly via the
  explicit `Prop` definition `Papers.arxiv_2408_14631.rosenauKdVCauchyEntropyConjecture`
  against `TauCeti.PDE.IsKruzkovEntropySolution1D` (from
  `PaperLib.Analysis.PDE.ScalarLaxOleinik.KruzkovBridge`), alongside unconditional proofs of
  the supporting ODE dispersion scaling threshold (`delta_le_of_monotoneTW_of_lt_half`),
  uniform positive lower bound for `\alpha \ge 1/2`
  (`inf_epsMin_ge_sideApproxMaxIntegral_of_half_le`), and `\alpha = 1/2` boundary discontinuity
  (`boundary_discontinuity_quadratic`).
- Numerical plots (`Figures 3–5`, `Figure B.7`; the phase-plane schematics of `Figures 1, 2, 6`
  are formalized in `Trapping`, `SmallDelta`, and `LargeAlpha`), informal higher-order asymptotic
  expansions (`Z_0 + \sqrt{\delta} Z_1 + \cdots`, numerical minimum `-0.40827/\sqrt{\delta}`), and open
  problems in Section 6 (`MBCG.tex:1495-1536`, including uniqueness of the minimum of
  `\epsilon_{\min}(\alpha, \delta)` for `\alpha > 1/2`, higher-order boundary values `\tau_k`,
  global PDE theory, and the generalized Burgers–Rosenau equation `(\ref{Ros2})`) are left as
  unclaimed remarks/open problems as in the paper.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2408_14631.rosenauKdVCauchyEntropyConjecture` states the open Cauchy entropy-convergence conjecture (`MBCG.tex:1487-1493`) as a standalone `Prop` definition against `TauCeti.PDE.IsKruzkovEntropySolution1D` (not used as a hypothesis in any proved theorem).

## Module Inventory

- [`Papers/arxiv_2408_14631.lean`](Papers/arxiv_2408_14631/) — Umbrella module exporting all
  paper modules.
- [`Defs.lean`](Papers/arxiv_2408_14631/Defs.lean) — Core definitions: `waveSpeed`, `reactionG`, `maxNegG`,
  `rosenauFlux`, `twSysField`, `IsMonotoneTravellingWaveSol`, `IsMonotoneTravellingWave`,
  `wavePhaseProfile`, `negPhaseSlope`, `linearThreshold`, `chiPlus`, `chiMinus`, `thetaPlus`,
  `ApproachesMainDirection`, `ApproachesSideDirection`, `epsMin`, `epsTilde`, `deltaAlpha`,
  `IsLinearlyDetermined`, `IsNonlinearlyDetermined`, `IsZeroDispersionMonotoneTW`,
  `epsMinZeroDisp`, `hadelerRotheH`, `ampMaxA`, `sideApproxMaxIntegral`, `muBound`,
  `IsRosenauKdVCauchySol`, and `rosenauKdVCauchyEntropyConjecture`.
- [`Prelims.lean`](Papers/arxiv_2408_14631/Prelims.lean) — Properties of `g`, convexity, unique extremum `\bar{u}`, and
  eigenvalue partial derivatives (Lemmas `\ref{rot}` and `\ref{rot1}`).
- [`PhasePlane.lean`](Papers/arxiv_2408_14631/PhasePlane.lean) — Vector-field `C^2` regularity, ODE equivalence,
  a priori bound `F \le \sqrt{2K/\delta}`, vanishing of `v'` at `\pm\infty`, and the `F(v)` ODE.
- [`Trapping.lean`](Papers/arxiv_2408_14631/Trapping.lean) — Exponential-multiplier barrier trapping and compact trapping
  extraction of heteroclinic monotone travelling waves (`(\ref{ineq})`).
- [`Asymptotics.lean`](Papers/arxiv_2408_14631/Asymptotics.lean) — Threshold `\epsilon \ge \epsilon_0(\delta)` at
  `(u_+, 0)`, `C^1` side manifold construction, and `PlanarNodeDichotomy` main/side dichotomy.
- [`Manifolds.lean`](Papers/arxiv_2408_14631/Manifolds.lean) — Saddle unstable manifold at `(u_-, 0)` via
  `PlanarSaddleManifold`, global separatrix uniqueness via `PlanarSeparatrix`, and parameter-limit
  closedness of monotone travelling waves.
- [`GeneralAlpha.lean`](Papers/arxiv_2408_14631/GeneralAlpha.lean) — Large-`\epsilon` existence (Theorem `\ref{thex}`),
  upward monotonicity in `\epsilon` (Theorem `\ref{thex1}`), phase-profile ordering (Corollary
  `\ref{moneps1}`), and `\epsilon_{\min}` attainment.
- [`PerturbMain.lean`](Papers/arxiv_2408_14631/PerturbMain.lean) — Perturbation stability of main-direction travelling
  waves (`exists_monotoneTW_perturb_of_approachesMain`).
- [`SideMainContinuity.lean`](Papers/arxiv_2408_14631/SideMainContinuity.lean) — Side/main classification at
  `\epsilon_{\min}` (Lemma `\ref{sm}`), continuity of `\delta \mapsto \epsilon_{\min}(\alpha,
  \delta)` (Theorem `\ref{cont}`), and monotonicity in `\alpha` (Theorem `\ref{theoMonAlpha}`).
- [`LinearDeterminacy.lean`](Papers/arxiv_2408_14631/LinearDeterminacy.lean) — Global linear determinacy at
  `\alpha = 0`, large-`\delta` linear determinacy and monotonicity of `\alpha \mapsto \delta_\alpha`
  (Theorem `\ref{theolin}`), and `ampMaxA`/`hadelerRotheH` peak identities.
- [`SmallDelta.lean`](Papers/arxiv_2408_14631/SmallDelta.lean) — Unified small-`\delta` crossing lemma (Lemma
  `\ref{Ldel0}`) and existence with main-direction convergence (Theorem `\ref{smdelta}`).
- [`SmallAlpha.lean`](Papers/arxiv_2408_14631/SmallAlpha.lean) — Small-`\alpha` power bound (Lemma `\ref{c0}`),
  `\alpha = 1/2` integral lower bound (`3/8` for `f(v) = v^2 / 2`), Formalization Note 1
  disproof at `\alpha = 0` and repair on `0 < \alpha \le 1/2` (Lemma `\ref{nlinLess}`), strict
  monotonicity in `\delta` (Theorem `\ref{theoMondelta}`), and zero limit (Lemma `\ref{del00}`).
- [`ZeroDispersion.lean`](Papers/arxiv_2408_14631/ZeroDispersion.lean) — Zero-dispersion threshold
  `\epsilon_{\min}(\alpha) = H(\alpha)` (Lemma `\ref{epsmin}`), `\alpha \to (1/2)^+` limit,
  repaired large-`\alpha` asymptotics and Formalization Note 2 counterexample, and
  `\tilde{\epsilon}(\alpha) < \epsilon_{\min}(\alpha)` (Corollary `\ref{epsineq}`).
- [`LargeAlpha.lean`](Papers/arxiv_2408_14631/LargeAlpha.lean) — Small-`\delta` non-existence below `\epsilon_{\min}(\alpha)`
  (Theorem `\ref{thint}`), limit `\lim_{\delta \to 0^+} \epsilon_{\min}(\alpha, \delta) =
  \epsilon_{\min}(\alpha)` (Theorem `\ref{limit0}`), attainment of `\tilde{\epsilon}(\alpha) > 0`,
  small-`\delta` nonlinear determinacy for `\alpha \ge 1/2` (Corollary `\ref{nld2}`), and
  non-monotonicity in `\delta` (Lemmas `\ref{md}`, `\ref{mi}`).
- [`HalfAlphaLimit.lean`](Papers/arxiv_2408_14631/HalfAlphaLimit.lean) — Appendix `\ref{three}`: inner approximation
  `sideApproxZ0`, nonnegativity equivalence, and rigorous matched-barrier proof of
  `\lim_{\delta \to 0^+} \epsilon_{\min}(1/2, \delta) = sideApproxMaxIntegral` (`= 3/8` for
  `f(v) = v^2 / 2`).
- [`AppendicesAndExamples.lean`](Papers/arxiv_2408_14631/AppendicesAndExamples.lean) — Flux saturation regimes,
  conjecture scaling necessity and `\alpha = 1/2` boundary discontinuity, Appendix `\ref{HR}`
  Hadeler–Rothe computations, Appendix `\ref{epst}` monotonicity/lower bounds with Formalization
  Note 3 disproof (`f(v) = 12 v^2`) and repair, and joint non-vacuity witness.

## Formalization Notes

This note documents three minor quantitative discrepancies encountered while formalizing
Gnord Maypaokha, Nabil Bedjaoui, Joaquim M. C. Correia, and Michael Grinfeld, *"Travelling
waves in a dispersion--saturating diffusion equation"* (`arXiv:2408.14631`, compiled TeX
source in `MBCG.tex`). In each case, the Lean formalization
proves a counterexample to the literal unguarded statement together with the sharp repaired
statement and all downstream consequences strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

### 1. Boundary case `\alpha = 0` in Lemma `\ref{nlinLess}` (`MBCG.tex:998-1003`)

- **Compiled statement**: Lemma `\ref{nlinLess}` states *"For `\alpha \le 1/2`, `(\ref{twsys})`
  is nonlinearly determined for `\delta > 0` small enough"*, noting that it follows from
  Lemma `\ref{c0}`. Under the standing hypothesis `\alpha \ge 0` (`MBCG.tex:159`), this range
  includes `\alpha = 0`.
- **Discrepancy**: As noted earlier in the remark at `MBCG.tex:712-715`, when `\alpha = 0` the
  system reduces to the classical KdV-Burgers / KPP travelling-wave problem, where
  `\epsilon_{\min}(0, \delta) = \epsilon_0(\delta)` holds for every `\delta > 0`, so linear
  determinacy holds globally and nonlinear determinacy never occurs.
- **Formal disproof and repair**:
  - `Papers.arxiv_2408_14631.nlinLess_counterexample_at_zero` shows that under all standing
    hypotheses on `f`, `u_+ < u_-`, and `\delta > 0`, `IsNonlinearlyDetermined f uPlus uMinus 0 δ`
    is false (using `epsMin_eq_linearThreshold_at_zero`).
  - `Papers.arxiv_2408_14631.nlinLess_counterexample_at_zero_quadratic` verifies this
    concretely together with joint non-vacuity of the standing hypotheses on the Burgers flux
    `f(v) = v^2 / 2`, `u_+ = 0`, `u_- = 2`.
  - `Papers.arxiv_2408_14631.nonlinearlyDetermined_small_delta_of_Ioc` proves the sharp
    repaired statement on `0 < \alpha \le 1/2`, showing small-`\delta` nonlinear determinacy and
    `\delta_\alpha > 0`.

### 2. Missing scale factor `S` in the large-`\alpha` asymptotic of `H(\alpha)` (`MBCG.tex:1136-1139`)

- **Compiled statement**: In Section `\ref{more}` (`MBCG.tex:1136-1139`), following Lemma
  `\ref{epsmin}` where `H(\alpha) = 2^\alpha S (\alpha / (2\alpha - 1))^\alpha \sqrt{2\alpha - 1}`
  and `S = \max_{v \in [u_+, u_-]} (-g(v))`, the large-`\alpha` asymptotic is written as
  `H(\alpha) \sim \sqrt{2e}\sqrt{\alpha} + O(1/\sqrt{\alpha})`.
- **Discrepancy**: Expanding `(2 \alpha / (2\alpha - 1))^\alpha = (1 - 1/(2\alpha))^{-\alpha}
  = \sqrt{e}(1 + O(1/\alpha))` and `\sqrt{2\alpha - 1} = \sqrt{2\alpha}(1 + O(1/\alpha))`
  retains the factor `S`, yielding `H(\alpha) = S\sqrt{2e}\sqrt{\alpha} + O(1/\sqrt{\alpha})`.
  The missing factor `S` breaks the additive remainder bound whenever `S \ne 1` (for instance,
  for the paper's canonical quadratic example `f(v) = v^2 / 2`, `u_+ = 0`, `u_- = 2`, where
  `S = 1/2`).
- **Formal disproof and repair**:
  - `Papers.arxiv_2408_14631.hadelerRotheH_asymptotics_repaired` proves the corrected
    remainder estimate `H(\alpha) - S\sqrt{2e}\sqrt{\alpha} = O(1/\sqrt{\alpha})` as
    `\alpha \to \infty`, and `Papers.arxiv_2408_14631.hadelerRotheH_ratio_tendsto_one`
    proves `H(\alpha) / (S\sqrt{2e}\sqrt{\alpha}) \to 1` for `S \ne 0`.
  - `Papers.arxiv_2408_14631.hadelerRotheH_asymptotics_counterexample` proves that the
    unscaled remainder `H(\alpha) - \sqrt{2e}\sqrt{\alpha}` fails to be `O(1/\sqrt{\alpha})` for
    every `S \ne 1`.
  - `Papers.arxiv_2408_14631.hadelerRotheH_asymptotics_counterexample_burgers` instantiates
    the disproof on `f(v) = v^2 / 2`, `u_+ = 0`, `u_- = 2` (where
    `Papers.arxiv_2408_14631.maxNegG_burgers_zero_two` gives `S = 1/2`).

### 3. Missing factor `-g'(u_+)` in the lower bound for `\delta_\alpha` (`MBCG.tex:1750-1755`)

- **Compiled statement**: Appendix `\ref{epst}` (`MBCG.tex:1750-1755`) derives the lower bound
  `\tilde{\epsilon}(\alpha) \ge \mu(\alpha)` for `\alpha > 1/2` and concludes that
  `\delta_\alpha \ge \mu(\alpha)^2 / 4`.
- **Discrepancy**: At `\delta = \delta_\alpha`, continuity gives
  `\mu(\alpha) \le \tilde{\epsilon}(\alpha) \le \epsilon_{\min}(\alpha, \delta_\alpha) =
  \epsilon_0(\delta_\alpha) = 2 \sqrt{\delta_\alpha}\sqrt{-g'(u_+)}`. Squaring yields
  `\delta_\alpha \ge \mu(\alpha)^2 / (4(-g'(u_+)))`. The literal formula `\mu(\alpha)^2 / 4`
  specializes to `-g'(u_+) = 1` (the normalization for `f(v) = v^2 / 2`, `u_+ = 0`, `u_- = 2`)
  and fails when `-g'(u_+)` is larger than `3/2` (because `\mu(\alpha)` scales linearly with `f`
  while `\delta_\alpha` scales linearly with `f` via the barrier estimate, so `\mu(\alpha)^2 / 4`
  scales quadratically with `f`).
- **Formal disproof and repair**:
  - `Papers.arxiv_2408_14631.deltaAlpha_ge_repaired` proves the corrected lower bound
    `\mu(\alpha)^2 / (4(-deriv (reactionG f uPlus uMinus) uPlus)) \le deltaAlpha f uPlus uMinus α`
    for all `\alpha > 1/2` and all admissible `f, u_+ < u_-`.
  - `Papers.arxiv_2408_14631.deltaAlpha_lower_bound_counterexample` proves that for the
    admissible quadratic flux `f(v) = 12 v^2` with `u_+ = 0`, `u_- = 2`, and `\alpha = 1`, we
    have `\mu(1) = 18` (`\mu(1)^2 / 4 = 81`) while `\delta_1 \le 81/8 < 81`.
