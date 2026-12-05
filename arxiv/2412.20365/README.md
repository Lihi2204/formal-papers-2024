# Accelerated Regularized Learning in Finite N-Person Games (`arXiv:2412.20365v1`)

Lean 4 formalization of the continuous-time, discrete-time full-information, realization-based
stochastic, and bandit-feedback convergence theorems for **Follow-the-Accelerated-Leader (`FTXL`)**
in finite $N$-person normal-form games, proved strictly inside `namespace Papers.arxiv_2412_20365`
with zero `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) —
zero megatheorems and zero conjecture/RH/GRH axioms.

## Source & Attribution

- **Title**: *Accelerated regularized learning in finite N-person games*
- **Author(s)**: Kyriakos Lotidis, Angeliki Giannou, Panayotis Mertikopoulos, Nicholas Bambos
- **Copyright**: Copyright © 2024 Kyriakos Lotidis, Angeliki Giannou, Panayotis Mertikopoulos, Nicholas Bambos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.20365 (`arXiv:2412.20365v1`); arXiv cs.GT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Every mathematical definition, lemma, proposition, example, and theorem in the compiled
  LaTeX source of `arXiv:2412.20365v1` (`Main.tex` through `Appendix/App-Discrete-Stoch.tex`) is
  formalized, using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`GameTheory.mixedPayoff`,
  `GameTheory.IsMixedNashEquilibrium`, `Convexity.StdSimplex`, `InformationTheory.softmax`,
  `Finset.logSumExp`, `MeasureTheory.discreteBdgConst`, `ProbabilityTheory.Kernel.trajMeasure`,
  `Filtration.piLE`).
- **Case-1 Statement Repairs**: Four literal statements in the source paper exhibit discrepancies
  under their stated hypotheses (`prop:ftxl-friction` vanishing friction, `prop:ftxl-friction`
  non-vanishing friction $C > 0$, and deterministic-$C$ bounds holding on the full convergence event
  $\{x_n \to x^*\}$ in `thm:FTXL-pure` and `thm:FTXL-bandit`). Each literal statement is refuted on
  concrete finite games under standard Lean axioms in `ErrataCounterexamples.lean` and sharply
  repaired in `DiscreteFriction.lean`, `StochPure.lean`, and `StochBandit.lean`. See
  [Formalization Notes](#formalization-notes) for exact line-by-line references.
- **Empirical Figures & Non-Theorem Appendices**: `Body/Results.tex:164-192` (`fig:numerics`),
  `Body/Results.tex:286-309`, and `Appendix/App-Simulations.tex` report Python 3.11.5 simulation
  plots comparing `(FTXL)` and `(EW)` on a 3×3 zero-sum game and a 100-player congestion game, and
  `Appendix/App-Other.tex` gives an informal commentary on linear coupling. No theorem statement or
  proof depends on `fig:numerics`, and the empirical simulation scripts/plots are not formalized.

## Module Map

- [Papers/arxiv-2412.20365.lean](Papers/arxiv_2412_20365/): root umbrella module exporting all ten
  development submodules.
- [Defs.lean](Papers/arxiv_2412_20365/Defs.lean): finite games, `payoffVector`, `payoffField`, `IsStrictMixedNashEquilibrium`,
  `eqGap`, `eqDrift`, `profileDist`, `DecomposableKernel`, `negEntropyKernel`, `mirrorSimplex`,
  `mirrorProfile`, `logitSimplex`, `logitProfile`, `IsContinuousFtxlOrbit`,
  `IsContinuousFtxlConstFrictionOrbit`, `IsDiscreteFtxlRec`, `IsDiscreteFtxlFrictionRec`,
  `IsDiscreteFtxlConstFrictionRec`, `banditMixWeight`, `banditIweSignal`, `IsRealizationFtxl`,
  `IsBanditFtxl`.
- [Regularizers.lean](Papers/arxiv_2412_20365/Regularizers.lean): strict convexity of `DecomposableKernel`, KKT conditions
  for `mirrorSimplex`, logit equivalence (`mirrorProfile_negEntropyKernel_eq_logitProfile`),
  regularizer convergence (`one_sub_weights_mirrorSimplex_le`, `tendsto_mirrorProfile_pure`),
  continuity of mirror maps, and score-dominance neighborhoods (`score_dom_of_strictNE`,
  `exists_delta_score_diff_lt`).
- [DiscreteFriction.lean](Papers/arxiv_2412_20365/DiscreteFriction.lean): algebraic sum-product identity
  (`discrete_sum_prod_eq_of_add_one_ne_zero`, `discrete_sum_prod_eq`), `singlePlayerGapGame`,
  and repaired discrete vanishing-friction and non-vanishing-friction propositions
  (`prop_ftxl_vanishing_friction_repaired`, `prop_ftxl_const_friction_repaired`).
- [Continuous.lean](Papers/arxiv_2412_20365/Continuous.lean): global ODE orbit existence on `singlePlayerGapGame`, exact
  single-player benchmark (`ex_single`), and local superlinear/exponential convergence for
  vanishing and constant friction (`thm_FTXL_cont`, `thm_ftxl_cont_const` and wrappers).
- [DiscreteFull.lean](Papers/arxiv_2412_20365/DiscreteFull.lean): explicit construction of full-information 1-based
  discrete `(FTXL)` trajectories and local superlinear convergence (`thm_FTXL_full`,
  `thm_FTXL_full_of_strict`, `thm_FTXL_full_logit`).
- [MartingaleMaximal.lean](Papers/arxiv_2412_20365/MartingaleMaximal.lean): generalized Hölder inequalities for finite
  nonnegative sums (`rpow_sum_mul_le_holder_gen`, `rpow_sum_sq_mul_sq_le_holder`), 1-to-0 shifted
  filtrations, and the discrete martingale maximal bound (`martingale_maximal_bound`,
  `martingale_maximal_bound_sum`).
- [StochTraj.lean](Papers/arxiv_2412_20365/StochTraj.lean): canonical Ionescu–Tulcea product probability spaces
  (`trajMeasSpace`, `trajFiltration`) and explicit trajectory constructions for realization-based
  (`isRealizationFtxl_traj`, `exists_realizationFtxl_traj`) and bandit-feedback `(FTXL)`
  (`isBanditFtxl_traj`, `exists_banditFtxl_traj`), plus elementary power-sum integral bounds.
- [StochPure.lean](Papers/arxiv_2412_20365/StochPure.lean): high-probability local superlinear convergence under
  realization-based feedback (`thm_FTXL_pure`, `thm_FTXL_pure_of_strict`, `thm_FTXL_pure_logit`).
- [StochBandit.lean](Papers/arxiv_2412_20365/StochBandit.lean): high-probability local superlinear convergence under
  explicit-exploration `(IWE)` bandit feedback (`thm_FTXL_bandit`, `thm_FTXL_bandit_of_strict`,
  `thm_FTXL_bandit_logit`).
- [ErrataCounterexamples.lean](Papers/arxiv_2412_20365/ErrataCounterexamples.lean): concrete counterexamples and
  standing-hypothesis non-vacuity witnesses for all four Case-1 discrepancies.

## Paper-to-Lean Theorem Correspondence

| Paper Reference (`arXiv:2412.20365v1`) | Source Location | Lean Declaration (`Papers.arxiv_2412_20365.*`) |
| --- | --- | --- |
| Mixed payoff, strict NE, drift $c$ | `Body/Prelims.tex:26-61`, `Body/Continuous.tex:214-222` | `payoffVector`, `IsStrictMixedNashEquilibrium`, `eqGap`, `eqDrift` (`Defs.lean`) |
| Decomposable regularizer & logit map | `Body/Prelims.tex:84-139`, `Appendix/App-Regularizers.tex:7` | `DecomposableKernel`, `negEntropyKernel`, `mirrorSimplex`, `logitSimplex` (`Defs.lean`) |
| `(FTXL-D)` ODE (vanishing & constant friction) | `Body/Continuous.tex`, `Appendix/App-Continuous.tex:136-147` | `IsContinuousFtxlOrbit`, `IsContinuousFtxlConstFrictionOrbit` (`Defs.lean`) |
| `(FTXL)` discrete updates & feedback models | `Body/Results.tex:27-79, 240-250`, `Appendix/App-Discrete-Full.tex:11-23, 158-170` | `IsDiscreteFtxlRec`, `IsDiscreteFtxlFrictionRec`, `IsDiscreteFtxlConstFrictionRec`, `banditIweSignal`, `IsRealizationFtxl`, `IsBanditFtxl` (`Defs.lean`) |
| Lemma `lem:reg-conv` | `Appendix/App-Regularizers.tex:9-15` | `one_sub_weights_mirrorSimplex_le`, `tendsto_mirrorSimplex_pure`, `tendsto_mirrorProfile_pure` (`Regularizers.lean`) |
| Lemma `lem:score-dom` | `Appendix/App-Continuous.tex:10-22` | `score_dom_of_strictNE` (`Regularizers.lean`) |
| Example `ex:single` | `Body/Continuous.tex:249-274` | `ex_single`, `continuousFtxlOrbit_singlePlayerGapGame_exists` (`Continuous.lean`) |
| Theorem `thm:FTXL-cont` | `Body/Continuous.tex:200-235` | `thm_FTXL_cont`, `thm_FTXL_cont_of_strict`, `thm_FTXL_cont_logit` (`Continuous.lean`) |
| Theorem `thm:ftxl-cont-const` | `Appendix/App-Continuous.tex:149-173` | `thm_ftxl_cont_const`, `thm_ftxl_cont_const_of_strict`, `thm_ftxl_cont_const_logit` (`Continuous.lean`) |
| Lemma `lem:discrete-sums` | `Appendix/App-Discrete-Full.tex:74-80` | `discrete_sum_prod_eq`, `discrete_sum_prod_eq_of_add_one_ne_zero` (`DiscreteFriction.lean`) |
| Proposition `prop:ftxl-friction` (vanishing) | `Appendix/App-Discrete-Full.tex:26-35` | `prop_ftxl_vanishing_friction_repaired` (`DiscreteFriction.lean`); disproof `not_prop_ftxl_vanishing_friction_literal` (`ErrataCounterexamples.lean`) |
| Proposition `prop:ftxl-friction` (constant) | `Appendix/App-Discrete-Full.tex:172-181` | `prop_ftxl_const_friction_repaired` (`DiscreteFriction.lean`); disproof `not_prop_ftxl_const_friction_pos_const` (`ErrataCounterexamples.lean`) |
| Theorem `thm:FTXL-full` | `Body/Results.tex:114-142` | `thm_FTXL_full`, `thm_FTXL_full_of_strict`, `thm_FTXL_full_logit`, `exists_discreteFtxlRec_full` (`DiscreteFull.lean`) |
| Lemma `lem:martingale-bound` | `Appendix/App-Discrete-Stoch.tex:10-20` | `martingale_maximal_bound`, `martingale_maximal_bound_sum` (`MartingaleMaximal.lean`) |
| Theorem `thm:FTXL-pure` | `Body/Results.tex:194-218` | `thm_FTXL_pure`, `thm_FTXL_pure_of_strict`, `thm_FTXL_pure_logit` (`StochPure.lean`); disproof `not_thm_FTXL_pure_literal_on_conv_event` + `nonvacuity_realizationFtxl` (`ErrataCounterexamples.lean`) |
| Theorem `thm:FTXL-bandit` | `Body/Results.tex:255-280` | `thm_FTXL_bandit`, `thm_FTXL_bandit_of_strict`, `thm_FTXL_bandit_logit` (`StochBandit.lean`); disproof `not_thm_FTXL_bandit_literal_on_conv_event` + `nonvacuity_banditFtxl` (`ErrataCounterexamples.lean`) |

## Formalization Notes

Source paper: Kyriakos Lotidis, Angeliki Giannou, Panayotis Mertikopoulos, and Nicholas Bambos,
*Accelerated regularized learning in finite N-person games*, `arXiv:2412.20365v1` (CC BY 4.0).

Every mathematical statement in the compiled source of `arXiv:2412.20365v1` is formalized in
`Papers.arxiv_2412_20365`. Four statements in the source manuscript exhibit minor literal
discrepancies under their stated hypotheses; in each case, we formalize a concrete disproof and
standing-hypothesis non-vacuity witness under standard Lean axioms in
`Papers/arxiv-2412.20365/ErrataCounterexamples.lean` and prove the sharp repaired theorem in the
corresponding development module.

---

### 1. Vanishing-Friction Discrete Asymptotic Constant and Linear Term

- **Source location**: `Appendix/App-Discrete-Full.tex:26-35` (`prop:ftxl-friction`, vanishing
  friction $r / n$, `arXiv:2412.20365v1`).
- **Literal claim**: For the single-player game $u(\mathrm{true}) - u(\mathrm{false}) = 1$ under
  vanishing-friction discrete `(FTXL)` with $x_n = \Lambda(y_n)$, the paper states
  $$\|x_T - x^*\|_\infty \sim \exp\!\left(C - \frac{\gamma^2 T^2}{2(\gamma r + 1)}\right)$$
  (meaning ratio $\to 1$ as $T \to \infty$) for some $C > 0$.
- **Discrepancy**: Because the score difference sums $m$ from $1$ to $T - 1$ rather than integrating
  $t$ continuously, $\sum_{m=1}^{T-1} (m - \gamma r) / (1 + \gamma r)$ contributes a linear drift
  term $-\gamma^2 T / (2(\gamma r + 1))$ in the exponent in addition to $-\gamma^2 T^2 / (2(\gamma r + 1))$
  and the bounded $\Theta(T)$ term from $(1 - \gamma r/(1 + \gamma r)) T$. Consequently,
  $$\|x_T - x^*\|_\infty / \exp\!\left(C - \frac{\gamma^2 T^2}{2(\gamma r + 1)}\right) \to 0$$
  for every $C \in \mathbb{R}$, refuting convergence of the ratio to $1$.
- **Disproof theorem**:
  `Papers.arxiv_2412_20365.not_prop_ftxl_vanishing_friction_literal` (`ErrataCounterexamples.lean`,
  instantiated on `singlePlayerGapGame` with $\gamma = 1$, $r = 1$, $y_1 = 0$).
- **Sharp repair**:
  `Papers.arxiv_2412_20365.prop_ftxl_vanishing_friction_repaired` (`DiscreteFriction.lean`), which
  proves the exact quadratic logarithmic rate
  $$\frac{\log \|x_T - x^*\|_\infty}{T^2} \to -\frac{\gamma^2}{2(\gamma r + 1)}$$
  together with a uniform two-sided exponential sandwich
  $$\exp\!\left(C_0 - C_{\mathrm{lin}} T - \frac{\gamma^2 T^2}{2(\gamma r + 1)}\right) \le
    \|x_T - x^*\|_\infty \le
    \exp\!\left(C_1 + C_{\mathrm{lin}} T - \frac{\gamma^2 T^2}{2(\gamma r + 1)}\right)$$
  for all $T \ge 1$.
- *(Note on proof technique for `lem:discrete-sums`, `Appendix/App-Discrete-Full.tex:74-149`)*:
  The statement of `lem:discrete-sums` holds verbatim for all $m \ge 1$ and $a > 0$ (as well as
  all $a \in \mathbb{R}$ with $1 + a \ne 0$); the manuscript's algebraic proof writes $(m - k - a)! =
  \Gamma(m - k - a + 1)$, which encounters Gamma poles when $a \in \mathbb{N}$ and $k \le m - a$.
  Our formalization proves the identity directly by induction on $m \ge 1$ without dividing by Gamma
  values (`Papers.arxiv_2412_20365.discrete_sum_prod_eq_of_add_one_ne_zero` and
  `Papers.arxiv_2412_20365.discrete_sum_prod_eq`).

### 2. Positivity of $C$ in Non-Vanishing Friction Discrete FTXL

- **Source location**: `Appendix/App-Discrete-Full.tex:172-181` (`prop:ftxl-friction`,
  non-vanishing friction $r > 0$ with $\gamma r < 1$; duplicate label in source, `arXiv:2412.20365v1`).
- **Literal claim**: For the same single-player benchmark game under constant-friction discrete
  `(FTXL)`, the paper states $\|x_n - x^*\|_\infty \sim \exp(C - (\gamma / r) n)$ where "$C > 0$ is
  a constant that depends on the initialization of the algorithm".
- **Discrepancy**: The exact asymptotic exponent constant is
  $$C_0 = (y_{1,\mathrm{false}} - y_{1,\mathrm{true}}) + \frac{\gamma}{r} + \frac{1 - \gamma r}{r^2}.$$
  Even when restricted to arbitrarily small neighborhoods $\{x : \|x - x^*\|_\infty < \delta\}$
  ($\delta > 0$), choosing initial scores $y_1$ sufficiently close to $x^*$ (for example,
  $y_{1,\mathrm{false}} - y_{1,\mathrm{true}} = -(4 + |\log(\delta/2)|)$) makes $C_0 < 0$, so the
  ratio against $\exp(C - (\gamma/r) n)$ converges to $\exp(C_0 - C) < 1$ for every $C > 0$.
- **Disproof theorem**:
  `Papers.arxiv_2412_20365.not_prop_ftxl_const_friction_pos_const` (`ErrataCounterexamples.lean`,
  proved in local-neighborhood strength $\forall \delta > 0$ on `singlePlayerGapGame` with
  $\gamma = 1/2$, $r = 1$).
- **Sharp repair**:
  `Papers.arxiv_2412_20365.prop_ftxl_const_friction_repaired` (`DiscreteFriction.lean`), which
  proves $\|x_T - x^*\|_\infty / \exp(C_0 - (\gamma / r) T) \to 1$ for every initialization using the
  exact constant $C_0 \in \mathbb{R}$.

### 3. Deterministic-Constant Rate on the Entire Convergence Event in `thm:FTXL-pure`

- **Source location**: `Body/Results.tex:194-218` (`thm:FTXL-pure`, `arXiv:2412.20365v1`).
- **Literal claim**: For a strict Nash equilibrium $x^*$, confidence level $\delta > 0$, and
  sufficiently small $\gamma > 0$, there exists a neighborhood $U$ of $x^*$ such that
  $\mathbb{P}(x_n \to x^*) \ge 1 - \delta$ whenever $x_1 \in U$, and under logit best responses there
  exist deterministic constants $C, c > 0$ such that the stretched-exponential rate
  $$\|x_T - x^*\|_\infty \le \exp\!\left(C - c\gamma^2 \frac{T(T-1)}{2} + \frac{3}{5} c \gamma^{5/3} T^{5/3}\right)$$
  holds **on the entire convergence event** $\{x_n \to x^*\}$.
- **Discrepancy**: The martingale maximal bound in `Appendix/App-Discrete-Stoch.tex` establishes the
  rate on a high-probability good event $E \subseteq \{x_n \to x^*\}$ with $\mathbb{P}(E) \ge 1 - \delta$.
  On the complementary event $\{x_n \to x^*\} \setminus E$, trajectories can experience an arbitrarily
  long initial run of adverse realized opponent actions (driving scores away from $x^*$ before
  subsequently recovering and converging to $x^*$), violating any fixed deterministic constants
  $(C, c)$ at a finite horizon $T \ge 1$ with strictly positive probability.
- **Disproof and non-vacuity theorems**:
  - `Papers.arxiv_2412_20365.not_thm_FTXL_pure_literal_on_conv_event`
    (`ErrataCounterexamples.lean`), on the explicit two-player two-action game
    `Papers.arxiv_2412_20365.gameTwoPlayerBool` (with strict Nash equilibrium verified in
    `Papers.arxiv_2412_20365.isStrictMixedNashEquilibrium_gameTwoPlayerBool`), showing for every
    $\gamma > 0$, every neighborhood $U \in \mathcal{N}(x^*)$, and every deterministic $C \in \mathbb{R}$,
    $c > 0$ that a nonempty positive-probability subset of $\{x_n \to x^*\}$ violates the bound.
  - Standing-hypothesis non-vacuity witness: `Papers.arxiv_2412_20365.nonvacuity_realizationFtxl`
    (`ErrataCounterexamples.lean`).
- **Sharp repair**:
  `Papers.arxiv_2412_20365.thm_FTXL_pure`, `Papers.arxiv_2412_20365.thm_FTXL_pure_of_strict`,
  and `Papers.arxiv_2412_20365.thm_FTXL_pure_logit` (`StochPure.lean`), proving that there exists
  a measurable good event $E \subseteq \{x_n \to x^*\}$ with $\mathbb{P}(E) \ge 1 - \delta$ on which
  the stretched-exponential bound holds uniformly with deterministic $C > 0$ and $c = \mathrm{eqDrift}(u, a^*) > 0$
  for all $\omega \in E$ and all $T \ge 1$.

### 4. Deterministic-Constant Rate on the Entire Convergence Event in `thm:FTXL-bandit`

- **Source location**: `Body/Results.tex:255-280` (`thm:FTXL-bandit`, `arXiv:2412.20365v1`).
- **Literal claim**: Under bandit `(IWE)` feedback with exploration schedule $\varepsilon_n \propto n^{-\ell_\varepsilon}$
  ($\ell_\varepsilon \in (0, 1/2)$), confidence level $\delta > 0$, and sufficiently small
  $\gamma > 0$, there exists a neighborhood $U$ of $x^*$ such that $\mathbb{P}(x_n \to x^*) \ge 1 - \delta$
  whenever $x_1 \in U$, and under logit best responses there exist deterministic constants $C, c > 0$
  such that
  $$\|x_T - x^*\|_\infty \le \exp\!\left(C - c\gamma^2 \frac{T(T-1)}{2} + \frac{5}{9} c \gamma^{9/5} T^{9/5}\right)$$
  holds **on the entire convergence event** $\{x_n \to x^*\}$.
- **Discrepancy**: As in Item 3, for any deterministic $C \in \mathbb{R}$ and $c > 0$, trajectories
  can sample suboptimal exploratory actions throughout an arbitrarily long prefix $1 \le k \le N$
  (leaving scores frozen until step $N + 1$, where the exponential bound drops strictly below the
  initial equilibrium distance) before hitting the optimal action at step $N + 1$ and converging to
  $x^*$. This event has strictly positive probability under the bandit canonical trajectory measure
  for every $\gamma > 0$ and every initialization near $x^*$.
- **Disproof and non-vacuity theorems**:
  - `Papers.arxiv_2412_20365.not_thm_FTXL_bandit_literal_on_conv_event`
    (`ErrataCounterexamples.lean`), on `singlePlayerGapGame` with exploration schedule
    `Papers.arxiv_2412_20365.banditSchedule` ($\varepsilon_n = \frac{1}{2} n^{-1/4}$).
  - Standing-hypothesis non-vacuity witness: `Papers.arxiv_2412_20365.nonvacuity_banditFtxl`
    (`ErrataCounterexamples.lean`).
- **Sharp repair**:
  `Papers.arxiv_2412_20365.thm_FTXL_bandit`, `Papers.arxiv_2412_20365.thm_FTXL_bandit_of_strict`,
  and `Papers.arxiv_2412_20365.thm_FTXL_bandit_logit` (`StochBandit.lean`), proving that there
  exists a measurable good event $E \subseteq \{x_n \to x^*\}$ with $\mathbb{P}(E) \ge 1 - \delta$ on
  which the rate bound holds uniformly for all $\omega \in E$ and all $T \ge 1$.
