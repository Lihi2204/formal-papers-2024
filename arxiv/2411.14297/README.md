# Formalization of `arXiv:2411.14297v2`: Limitations of GPD-Based Local Dimension Estimators

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ignacio del Amo, George Datseris, and Mark Holland, *"Limitations of the
Generalized Pareto Distribution-based estimators for the local dimension"*, `arXiv:2411.14297v2`
(`math.DS`, `nlin.CD`).

## Formalization Notes

The notes below record source statement discrepancies encountered while formalizing Ignacio del Amo,
George Datseris, and Mark Holland, *"Limitations of the Generalized Pareto Distribution-based
estimators for the local dimension"* (`arXiv:2411.14297v2`, `MAIN.tex`).
Every discrepancy listed below is verified by a compiling counterexample on canonical carriers in
`Papers/arxiv_2411_14297/Errata.lean` (`namespace Papers.arxiv_2411_14297`), paired with the
corrected form proved in the corresponding main module.

### 1. Conditioning Event in the Peaks-over-Threshold Equations (Section 2, `MAIN.tex:135, 139`)

- **Compiled source**: Equations `(2)` (`MAIN.tex:135`) and `(3)` (`MAIN.tex:139`) write
  $\mathbb{P}(X_n - g_q \le u \mid u > g_q)$, conditioning on $\{u > g_q\}$ rather than
  $\{X_n > g_q\}$.
- **Counterexample**: On the ergodic measure-preserving doubling map $y \mapsto 2y \pmod 1$ on
  `UnitAddCircle` with Lebesgue Haar measure (`volume`), $\zeta = 0$, $g = 1$, and $u = 2$, the
  event $\{x \mid 1 < 2\}$ is the full space, yielding conditional probability $1 - 2e^{-3}$ rather
  than $1 - e^{-2}$ (`erratum_cond_u_gt_threshold`). Moreover, for any fixed $u > 0$, $\{x \mid g < u\}$
  is empty for all $g \ge u$, so the literal limit as $g \to \infty$ is $0 \ne 1 - e^{-u}$
  (`erratum_cond_u_gt_threshold_limit`).
- **Formalization**: `Basic.lean` (`hittingObservable_ratio_sub_le`,
  `cond_hittingObservable_sub_le`, `tendsto_exceedanceCDF_exponential`,
  `tendsto_cond_hittingObservable_exponential`) conditions on $\{x \mid g < X_i(x)\}$.
- **Minor notation notes**: `MAIN.tex:141` and `160–161` switch threshold subscript from $g_q$ to
  $g_p$, and `MAIN.tex:148` writes $\lim_{r\to 0} \log f(r)/\log r = 0$ where $f$ stands for the
  slowly varying factor $l$.

### 2. Block-Maxima Normalization and Missing $\log 2$ Shift (Section 2, `MAIN.tex:179, 185`)

- **Compiled source**: For i.i.d. exponential variables $V_i$ with CDF $F_V(y) = 1 - e^{-y/\lambda}$
  (mean $\lambda > 0$) and moving maxima $U_i = \max\{V_{i-1}, V_i\}$ with $F_U(y) = F_V(y)^2$,
  `MAIN.tex:179` writes
  $\lim_{n\to\infty} \mathbb{P}(\max\{V_1,\dots,V_n\} < (y + \log n)/\lambda) = e^{-e^{-y}}$
  and `MAIN.tex:185` writes
  $\lim_{n\to\infty} \mathbb{P}(\max\{U_1,\dots,U_n\} < (y + \log n)/\lambda) = e^{-\theta e^{-y}}$
  with $\theta = 1/2$.
  1. Scaling by $1/\lambda$ instead of $\lambda$ is inverted relative to $F_V(y) = 1 - e^{-y/\lambda}$.
  2. For $U_i$, $\max_{0 \le i \le n} U_i = \max_{0 \le i \le n+1} V_i$, so the threshold
     $y + \log(n+1)$ calibrated to $F_V$ gives limit $e^{-e^{-y}}$; obtaining $e^{-(1/2)e^{-y}}$
     requires the $F_U$ quantile threshold $\lambda(y + \log(2(n+1)))$.
- **Counterexamples**:
  - `erratum_blockMax_exp_wrong_scale` shows that for i.i.d. mean-$2$ exponentials at $y = 0$, the
    literal threshold $(\log(n+1))/2$ drives the block-maximum probability to $0 \ne e^{-e^0}$.
  - `erratum_blockMax_movingMax_missing_log2` shows that even at $\lambda = 1$, using the threshold
    $y + \log(n+1)$ for $U_i$ converges to $e^{-e^{-y}} \ne e^{-(1/2)e^{-y}}$.
- **Formalization**: `MovingMaxPoT.lean` proves the corrected limits
  `tendsto_blockMax_exp`, `tendsto_prob_blockMax_exp`,
  `tendsto_prob_blockMax_movingMax_exp_same_thresh`, and
  `tendsto_prob_blockMax_movingMax_exp_quantile` (alongside `hasExtremalIndex_movingMax_exp` for
  $\theta = 1/2$).

### 3. Sign of the Threshold Shift in the Exponential PoT Excess Ratio (Section 2, `MAIN.tex:193–200`)

- **Compiled source**: `MAIN.tex:193` and `MAIN.tex:199` write
  $(F_V(y - g_p) - F_V(g_p)) / (1 - F_V(g_p))$ and
  $(F_V(y - g_p)^2 - F_V(g_p)^2) / (1 - F_V(g_p)^2)$ (with $y - g_p$ instead of $y + g_p$), while
  also writing $\mid y > g_q$ for $\mid V_n > g_q$ / $\mid U_n > g_q$, mixing $g_p$ and $g_q$, and
  writing $1 - e^{-x/\lambda}$ on lines `194, 200` for $1 - e^{-y/\lambda}$.
- **Counterexamples**: Since $F_V(y - g) = 0$ whenever $g > y$, `erratum_pot_exp_minus_thresh`
  proves that $(F_V(y - g) - F_V(g)) / (1 - F_V(g)) \to -\infty$ (`atBot`) as $g \to \infty$, and
  `erratum_pot_movingMax_minus_thresh` proves that for $y > 0$ the moving-maximum ratio is
  strictly negative for all sufficiently large $g$ and does not converge to $1 - e^{-y/\lambda}$.
- **Formalization**: `MovingMaxPoT.lean` proves `tendsto_pot_exp`, `tendsto_pot_movingMax_exp`,
  `tendsto_prob_pot_exp`, and `tendsto_prob_pot_movingMax_exp` using $y + g$.

### 4. Missing Exponent $i$ in the Cantor Embedding Series (Section 3.1, `MAIN.tex:227`, Eq. `(9)`)

- **Compiled source**: Equation `(9)` (`MAIN.tex:227`) writes $P(0.a_1 a_2 a_3 \dots) = \sum_{i=1}^\infty a_i / 3$,
  omitting the exponent $i$ in the denominator $3^i$.
- **Counterexamples**: On the sequence with $a_1 = 2$ and all other terms $0$, the literal series
  sums to $2/3 \ne 2/9 = \mathtt{cantorEmbedding}\,s$ (`erratum_cantorEmbedding_missing_pow`); on the
  constant sequence $a_i = 2$, the literal series $\sum 2/3$ is not summable
  (`erratum_cantorEmbedding_const_not_summable`).
- **Formalization**: `CantorShift.lean` (`cantorEmbedding`, `cantorEmbedding_eq_tsum`) uses
  $\sum_{i=0}^\infty a_i / 3^{i+1}$ (1-indexed $\sum_{i=1}^\infty a_i / 3^i$).

### 5. Extra $+ 1$ Term for $x \ge 1$ in the Inline Cantor Ball-Measure Formula (Section 3.1, `MAIN.tex:242`)

- **Compiled source**: For $r \ge 2/3^{N+1}$, `MAIN.tex:242` states the inline formula
  $\frac{1}{2^{N+1}}(1 + C(3^{N+1}(r - 3^{-(N+1)} - |\zeta - x_e|)))$ "with $C(x) + 1$ when
  $x \ge 1$".
- **Counterexample**: Because the Cantor ternary function $C$ is already capped at $C(x) = 1$ for
  $x \ge 1$, adding $1$ overcounts the measure: at $\zeta = 1/3 \in \mathcal{C}$, $N = 0$, and
  $r = 5/6$, we have $x = 3/2 \ge 1$, while substituting $C(3/2) + 1$ yields $3/2 \ne 1 =
  \mu_C(B_{5/6}(1/3))$ (`erratum_cantorBall_add_one_when_ge_one`).
- **Formalization**: `CantorBallMeasure.lean` (`cantorBernoulliMeasureReal_ball_eq_cantorFunction`)
  establishes the ball-measure formula uniformly across $3^{-(N+1)} \le r < 3^{-N}$ using
  `TauCeti.cantorFunction` directly.

### 6. Generality of the $b = 1/3$ Cantor Ball-Measure Ratio (Section 3.1, `MAIN.tex:246–251`)

- **Compiled source**: `MAIN.tex:246–251` states that by taking any point $\zeta \in \mathcal{C}$,
  any radius $r$, and $b = 1/3$, self-similarity yields
  $\mu_C(B_{r/3}(\zeta)) / \mu_C(B_r(\zeta)) = 1/2 = b^{\log 2 / \log 3}$.
- **Counterexample**: The ratio equals $1/2$ at $\zeta = 0$ for all $0 < r \le 1$
  (`cantorBernoulliMeasureReal_ball_zero_div_three`) and for every $\zeta \in \mathcal{C}$ at ternary
  radii $r = 3^{-k}$ (`cantorBernoulliMeasureReal_ball_div_three_eq_half_of_inv_three_pow`), but
  fails for general $\zeta \in \mathcal{C}$ and $r > 0$. Specifically, at $\zeta = 1/3 \in
  \mathcal{C}$ and $r = 1/2$, we have $\mu_C(B_{1/6}(1/3)) = 1/4$ and $\mu_C(B_{1/2}(1/3)) = 3/4$,
  giving ratio $1/3 \ne 1/2$ (`erratum_cantorBall_div_three_ne_half`).

### 7. Isolated Points Claim for the Fat Cantor Set (Section 3.2, `MAIN.tex:285`)

- **Compiled source**: `MAIN.tex:285` describes the fat Cantor set $A_C$ as "a nowhere dense set of
  isolated points and thus topologically equivalent to the middle third Cantor set".
- **Counterexample**: `fatCantorSet` is indeed compact, nowhere dense
  (`interior (closure fatCantorSet) = ∅`), and homeomorphic to `ℕ → Bool`
  (`fatCantorHomeomorphNatToBool`), and precisely because it is homeomorphic to the Cantor space
  (a perfect set), it has *no* isolated points: every $x \in A_C$ is a limit point of $A_C$
  (`erratum_fatCantor_no_isolated_points`).

### 8. Open vs. Closed Unit Disk in the Solenoid Torus (Section 3.4, `MAIN.tex:367–369`)

- **Compiled source**: `MAIN.tex:367` defines $V = \{(x, y) : x^2 + y^2 \le 1\}$ (the closed unit
  disk), while `MAIN.tex:369` writes $\mathbb{T}_S = \{(\varphi, v) \in W \times V: 0 \le \varphi <
  2\pi, |v| < 1\}$ (requiring strict inequality $|v| < 1$).
- **Counterexample**: The closed solid torus `solenoidTorus` contains boundary points such as
  $(0, (1, 0))$ with $\|v\| = 1$, whereas the open-disk torus $\{(\varphi, v) \mid \|v\| < 1\}$ fails
  to be compact (`erratum_solenoidTorus_boundary_and_noncompact`). Both the nested compact
  intersection construction of $A_S$ (`MAIN.tex:377`) and Appendix B (`MAIN.tex:597`, choosing
  $v_0 \in V$) require the closed unit disk $V = \mathtt{closedBall}\,0\,1$.
- **Formalization**: `SolenoidMap.lean` defines `solenoidDisk = Metric.closedBall 0 1` and
  `solenoidTorus = Set.univ ×ˢ solenoidDisk`.

### 9. Appendix B Index-Set Cardinality and Unit-Vector Angle Formula (Appendix B, `MAIN.tex:579, 593–594`)

- **Compiled source**:
  1. `MAIN.tex:579` writes $\Gamma_{i,j} = \{a_i, \dots, a_j\} \in \{0,1\}^{j-i}$ and states there
     are $2^{j-i}$ such sequences (and `MAIN.tex:580` writes $P_{\phi_k}$ for $P_{\varphi_k}$).
  2. `MAIN.tex:593–594` defines the unit vector $\overline{\varphi}_{j-1}^{\Gamma_{j,k}}$ using the
     angle $\varphi_k / 2^{k-j} + \sum_{i=j}^{k-1} a_i \pi / 2^{i-1}$ rather than the backward-angle
     formula from Eq. `(B1)` (`MAIN.tex:576`).
- **Counterexamples**:
  - For $i = j = 1$, the inclusive block $\{a_1\}$ has $2 = 2^{j-i+1}$ possibilities rather than
    $2^{1-1} = 1$ (`erratum_solenoid_gamma_card`).
  - At $k = 2, j = 1, \varphi_k = 0, a_1 = 0, a_2 = 1$, the literal angle formula in
    `MAIN.tex:593–594` evaluates to $0$ (unit vector $(1, 0)$), whereas Eq. `(B1)` produces
    $\varphi_0 = \pi/2$ and unit vector $(0, 1)$ (`erratum_solenoid_unitVec_formula`).
- **Formalization**: `SolenoidMeasureApprox.lean` (`solenoidBackAngle`, `solenoidFiberPoint`) uses
  the backward angles of Eq. `(B1)` consistently throughout Eq. `(B2)`.

### 10. Missing Square on Euclidean Distance in Eq. `(B3)` (Appendix B, `MAIN.tex:601–603`)

- **Compiled source**: Equation `(B3)` (`MAIN.tex:601–603`) writes the Cantor-comb ball measure
  approximation as
  $\frac{1}{2^k \pi} \sum_{\Gamma_{1,k}} \sqrt{r^2 - \|v_k^{\Gamma^*} - v_k^{\Gamma_{1,k}}\|}$
  with cutoff $r^2 < \|v_k^{\Gamma^*} - v_k^{\Gamma_{1,k}}\|$, omitting the square on
  $\|v_k^{\Gamma^*} - v_k^{\Gamma_{1,k}}\|$.
- **Counterexample**: At $a = \mathtt{solenoidDefaultA} = 0.076$, $k = 2$, $v_0 = 0$, $\varphi_k = 0$,
  $\gamma^* = (0, 0)$, and $r = \sqrt{2}\,a$, the closest sibling branch sits at distance $a$, while
  $r^2 = 2a^2 < a$. Consequently, the literal unsquared formula drops the sibling branch entirely,
  evaluates to $r / (4\pi)$, and produces ratio $1/2$ between $r/2$ and $r$, missing both the true
  two-branch contribution $(r + a)/(4\pi)$ and the pre-asymptotic scaling dip $1/(2 + \sqrt{2}) < 1/2$
  (`erratum_solenoidCombMeasure_missing_sq`).
- **Formalization**: `SolenoidMeasureApprox.lean` defines `solenoidCombTerm` and
  `solenoidCombMeasure` with $\|v^* - v\|^2$ inside the square root and proves the linear regime
  (`solenoidCombMeasure_eq_linear_of_lt_sibling`), two-branch regime
  (`solenoidCombMeasure_eq_two_branch`), and explicit dip `1 / (2 + Real.sqrt 2) < 1 / 2`
  (`solenoidCombMeasure_half_ratio_lt_half`).

## Source & Attribution

- **Title**: *Limitations of the Generalized Pareto Distribution-based estimators for the local dimension*
- **Author(s)**: Ignacio del Amo, George Datseris, Mark Holland
- **Copyright**: Copyright © 2024 Ignacio del Amo, George Datseris, Mark Holland (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.14297 (`arXiv:2411.14297v2`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2411_14297` and are proved strictly under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using canonical shared
types from `Mathlib`, `TauCeti`, and `PaperLib`.

- **Formalized mathematical content**: Every analytical definition, equation, derivation,
  dynamical model, and counterexample in `MAIN.tex` (Sections 2,
  3.1–3.4, 4.1–4.4, and Appendices A–B), together with joint non-vacuity witnesses and compiling
  disproofs on canonical carriers for all source discrepancies logged in
  `## Formalization Notes`.
- **Outside formal scope**: Empirical numerical simulations, phase-space sampling experiments, and
  diagnostic plots (Figures 2–9 of `MAIN.tex`, along with Monte Carlo / numerical ODE estimates such
  as $1.361$, $1.255$, $2.054$, $2.834$, $3.010$, $3.023$, and $1.2695\dots$) are computational
  experiments rather than formal mathematical theorems. Where the paper isolates an exact geometric
  mechanism underlying those experiments (such as the two-branch zooming oscillation model for Hénon
  sections or the Appendix B Cantor-comb approximation for the solenoid), the analytical mechanism
  itself is formalized.

## Module Overview

- `Papers/arxiv_2411_14297.lean`: root umbrella module re-exporting all 12 submodules below.
- `Papers/arxiv_2411_14297/Basic.lean`: Section 2 (`MAIN.tex:126–175`, Eqs. `(1)`–`(8)`) — hitting
  and self-orbit observables (`hittingObservable`, `selfOrbitObservable`), exceedance-to-ball
  equivalence (`cond_hittingObservable_sub_le`), guarded local dimension (`HasLocalDimensionAt`,
  linked to `MeasureTheory.lowerLocalDim`), regular variation (`IsRegularlyVaryingMeasureAt`,
  linked to `Asymptotics.IsRegularlyVaryingAtZero`), index uniqueness and $\gamma = \Delta^l_\zeta$
  (`localDim_eq_regularVariationIndex`), slow variation
  (`isSlowlyVaryingAtZero_ballMeasure_mul_rpow_neg`), and exponential Peaks-over-Threshold
  convergence (`tendsto_exceedanceCDF_exponential`, `tendsto_cond_hittingObservable_exponential`).
- `Papers/arxiv_2411_14297/MovingMaxPoT.lean`: Section 2 (`MAIN.tex:176–205`) — i.i.d. exponential
  process $V_i$ and moving maximum $U_i = \max(V_i, V_{i+1})$ (`movingMax`), extremal index
  $\theta = 1/2$ (`hasExtremalIndex_movingMax_exp`), block-maxima Gumbel limits showing the
  $\log 2$ quantile shift (`tendsto_prob_blockMax_movingMax_exp_same_thresh`,
  `tendsto_prob_blockMax_movingMax_exp_quantile`), and invariance of the PoT limit without $\theta$
  (`tendsto_prob_pot_exp`, `tendsto_prob_pot_movingMax_exp`).
- `Papers/arxiv_2411_14297/CantorShift.lean`: Section 3.1 (`MAIN.tex:212–230`, Eq. `(9)`) —
  iterated function system construction of the middle-thirds Cantor set (`cantorIFSStep_cantorSet`),
  symbolic coding (`cantorEmbedding`, `cantorEmbedding_eq_tsum`), shift conjugacy
  (`cantorShiftMap`, `cantorRealShift`), and ergodicity and Lebesgue singularity of the $(1/2, 1/2)$
  Bernoulli measure (`cantorBernoulliMeasure`).
- `Papers/arxiv_2411_14297/CantorBallMeasure.lean`: Section 3.1 (`MAIN.tex:239–251`,
  `Figures/Measure_cantor_ball.png`) — exact Devil's staircase formula
  $\mu_C(B_r(\zeta)) = C(\zeta + r) - C(\zeta - r)$, cylinder scaling, sibling endpoint $x_e$,
  exact inline piecewise formula (`cantorBernoulliMeasureReal_ball_eq_cantorFunction`),
  two-sided bounds $2^{-(N+1)} \le \mu_C(B_r(\zeta)) \le 2^{-N}$, and exact $b = 1/3$ ratios at
  $\zeta = 0$ and at ternary radii $r = 3^{-k}$.
- `Papers/arxiv_2411_14297/CantorRegularVariation.lean`: Section 3.1 (`MAIN.tex:244–252`, Eq. `(10)`)
  — local dimension $\log 2 / \log 3$ (`hasLocalDimensionAt_cantorBernoulliMeasure`), $b = 1/2$
  constant-ratio sequence (`cantorBernoulliMeasureReal_ball_zero_half_seq`), failure of regular
  variation at every $\zeta \in \mathcal{C}$ (`not_isRegularlyVaryingMeasureAt_cantorBernoulliMeasure`),
  non-convergence of the dyadic ratio $R(r)$ (`not_tendsto_ballMeasure_half_ratio_cantorBernoulliMeasure`),
  and extensions to $(p, 1 - p)$ Bernoulli measures (`not_isRegularlyVaryingMeasureAt_cantorBernoulliMeasureP`)
  and general self-similar 1D zero-measure Cantor sets $K_\alpha$ for $0 < \alpha < 1/2$
  (`volume_selfSimilarCantorSet_eq_zero`, `not_isRegularlyVaryingMeasureAt_selfSimilarCantorMeasure`).
- `Papers/arxiv_2411_14297/FatCantor.lean`: Section 3.2 (`MAIN.tex:283–321`) — non-autonomous tent
  maps (`fatCantorTent`), escape intervals (`fatCantorEscapeInterval`), surviving fat Cantor set
  (`fatCantorSet`), cylinder decomposition and homeomorphism `fatCantorHomeomorphNatToBool`,
  compactness and empty interior, exact Lebesgue measure series and lower bound $\mathrm{Leb}(A_C) >
  11/20$ (`eleven_div_twenty_lt_volume_real_fatCantorSet`), identification of the $(1/2, 1/2)$
  Bernoulli measure with normalized Lebesgue restriction, and a.e. regular variation and local
  dimension $1$.
- `Papers/arxiv_2411_14297/HenonMap.lean`: Section 3.3 (`MAIN.tex:324–361`,
  `Figures/Henon_zooms.png`) — planar Hénon diffeomorphism (`henonMap`, `henonHomeomorph`), Jacobian
  determinant $-b$ and area scaling (`volume_image_henonMap`), zero-Lebesgue invariant sets and
  singularity (`henonMap_invariantMeasure_singular`), analytical two-branch zooming oscillation model
  (`parallelLinesMeasure`, `parallelLinesMeasure_ball_ratio_sqrtTwo_mul_lt_one_third`), and contrast
  between stationary independent-reference exceedances (`hittingObservable_stationary_law`) and
  non-stationary single-orbit exceedances (`henonMap_selfOrbit_nonstationary`).
- `Papers/arxiv_2411_14297/SolenoidMap.lean`: Section 3.4 (`MAIN.tex:363–398`, Eqs. `(11)`–`(13)`)
  — Smale–Williams solenoid map on the solid torus (`solenoidMap`), compact attractor
  (`solenoidAttractor`), topological conjugacy with `Dynamics.dyadicSolenoid`, invariant Haar
  pushforward `solenoidMeasure`, Hausdorff dimension formula `solenoidDim`, exact cylinder ball
  measure (`solenoidMeasure_ball_eq`), and proof that `solenoidMeasure a` is not regularly varying
  at any point of `solenoidAttractor a` (`not_isRegularlyVaryingMeasureAt_solenoidMeasure`).
- `Papers/arxiv_2411_14297/SolenoidMeasureApprox.lean`: Section 3.4 (`MAIN.tex:380–384`, Eq. `(13)`)
  and Appendix B (`MAIN.tex:559–606`, Eqs. `(B1)`–`(B3)`) — uniform local Ahlfors regularity of
  `solenoidMeasure a` on `solenoidAttractor a` (`isAhlforsRegularUpTo_solenoidMeasure`), exact
  dimension coincidence $\dim_H(A_S) = \overline{\dim}_B(A_S) = \dim_P(A_S) = \dim_A(A_S) =
  1 - \log 2 / \log a$ (`dimH_solenoidAttractor`, `upperBoxDim_solenoidAttractor`,
  `packingDim_solenoidAttractor`, `assouadDim_solenoidAttractor`), exact local dimension everywhere
  on $A_S$ (`hasLocalDimensionAt_solenoidMeasure`), backward angles (`solenoidBackAngle`), forward
  fiber recursion (`solenoidFiberPoint`), connected-component diameter bound $2a^k \le 2/4^k$
  (`dist_solenoidFiberPoint_le_four_pow`), Cantor-comb ball measure approximation
  (`solenoidCombMeasure`), linear and two-branch regimes, and explicit scaling dip
  $1/(2 + \sqrt{2}) < 1/2$ (`solenoidCombMeasure_half_ratio_lt_half`).
- `Papers/arxiv_2411_14297/ContinuousSystems.lean`: Sections 4.1–4.3 (`MAIN.tex:404–490`, Eqs.
  `(14)`–`(16)`, `Figures/SchematicContinuousSystems.PNG`) — cluster duration scaling
  $\langle t_c \rangle = \langle i_c \rangle \Delta t = \Delta t / \theta$ and $\sqrt{N}$ quantile
  scaling (`meanClusterDuration_eq_meanClusterSize_mul`, `sqrtQuantile`), Lorenz 63 equilibria,
  phase-space divergence $-(\sigma + 1 + \beta)$, Lyapunov trapping, and global forward ODE flow
  (`existsUnique_globalForward_lorenz63`), and Lorenz 96 cyclic advection orthogonality, energy bound,
  and global forward ODE flow (`existsUnique_globalForward_lorenz96`).
- `Papers/arxiv_2411_14297/HenonHeilesAndCorrelation.lean`: Section 4.4 and Appendix A
  (`MAIN.tex:492–519, 545–558`, Eq. `(17)` and Eqs. `(A1)`–`(A2)`) — Hénon–Heiles Hamiltonian vector
  field and exact energy conservation (`henonHeilesEnergy_eq_const`), initial condition verification
  (`henonHeilesEnergy_initCond_lt_one_sixth`), and Grassberger–Procaccia correlation sum
  permutation invariance (`correlationSum_comp_equiv`) and equivalence with local dimension
  (`correlationSum`, `tendsto_log_div_log_iff_hasLocalDimensionAt`).
- `Papers/arxiv_2411_14297/Errata.lean`: compiling counterexamples on canonical carriers for all 10
  source discrepancies in `## Formalization Notes`, plus joint non-vacuity witnesses across every
  section.
