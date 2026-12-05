# Target Tracking: Statistics of Successive Successful Target Detection in Automotive Radar Networks (`arXiv:2411.18252v1`)

This directory contains a Lean 4 formalization of Gourab Ghatak, *"Target Tracking: Statistics of
Successive Successful Target Detection in Automotive Radar Networks"* (`arXiv:2411.18252v1`,
submitted November 6, 2025; updated November 7, 2025). All formal definitions, theorems, repairs,
and counterexamples are placed inside `namespace Papers.arxiv_2411_18252` and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Three statements from `arXiv:2411.18252v1` exhibit mathematical discrepancies and are formally
refuted and repaired in Lean 4 (see `## Refuted Key Results` and `## Formalization Notes` below):
1. **Theorem 2, Clause 2 (`main.tex:350`)**: the stated expected
   maximum run-length formula $\sum_{l=1}^T \zeta(l) - T\zeta(T + 1)$ is strictly smaller than
   $\mathbb{E}[L]$ whenever $T \ge 1$ and $\mathbb{E}[P_{\mathrm{d}}^{T+1}] > 0$; the true
   expectation $\mathbb{E}[L] = \sum_{\nu=1}^T P_{\mathrm{t}}(\nu)$ is proved in
   `TrackingStats.lean` and `FrameDesign.lean`.
2. **Lemma 3, Equation (8) (`main.tex:336`)**: the literal Equation (8)
   integral diverges radially at $\alpha \le 2$ (including the Section V benchmark $\alpha = 2$) and
   angularly over $\theta \in (0, 2\pi)$ for every $\alpha > 0$ because the Lemma 1 limits $a_i, b_i$
   fail outside $(\Omega/2, \Omega)$; the genuine 1D PPP + 2D PLCP model (`PLCPModel.lean`,
   `SpatialMoments.lean`) constructs the true $l$-th moments `trueCondDetectionMoment` for all
   $\alpha \in \mathbb{R}$, and `Eq8Divergence.lean` repairs Equation (8) on $(\Omega/2, \Omega)$
   for $\alpha > 2$.
3. **Lemma 1 (`main.tex:243`)**: the positive ordered limits $0 < a < b$ hold
   strictly on $\Omega/2 < \theta < \Omega$ rather than all $0 < \theta \le \pi/2$.

The Section V analytical models (`E1-PLCP`, `E2-PLCP`/`E-BLCP` decay functions), block-count
evaluations, and physical radar parameters underlying the Section V numerical simulation plots
(Figures 3–13) and CPU timing benchmarks (Table III) in `main.tex` are
formalized in `FrameDesign.lean` (the plotted numerical curves and empirical runtime measurements
are simulation illustrations of those analytical formulas).

## Refuted Key Results

* **Theorem 2, Clause 2 (`main.tex:350`, `arXiv:2411.18252v1`)** and
  **Appendix E (`main.tex:706`, `arXiv:2411.18252v1`)**:
  Refuted statement: $\mathbb{E}[L] = \sum_{l=1}^T \zeta(l) - T\zeta(T + 1)$ for maximum run
  length $L$.
  Disproof & witness theorems:
  `Papers.arxiv_2411_18252.theorem2_clause2_counterexample`,
  `Papers.arxiv_2411_18252.paperExpectedTrackingLength_lt_expected_maxRunLength`,
  `Papers.arxiv_2411_18252.expected_maxRunLength_one`,
  `Papers.arxiv_2411_18252.integral_paperExpectedTrackingLength_lt_expected_maxRunLength`,
  `Papers.arxiv_2411_18252.integral_spatial_paperExpectedTrackingLength_lt_expected_maxRunLength`
  (with standing-hypothesis non-vacuity via
  `Papers.arxiv_2411_18252.trueCondDetectionMoment_pos_and_le_one`,
  `Papers.arxiv_2411_18252.trueCondDetectionMoment_lt_one`, and
  `Papers.arxiv_2411_18252.automotive_radar_system_benchmark`).
  Downstream results not formalized (depend on refuted Theorem 2, Clause 2):
  None (Theorem 2 Clause 1 `(T - ν + 1)ζ(ν)` holds and is proved in
  `Papers.arxiv_2411_18252.expected_overlappingBurstCount` and
  `Papers.arxiv_2411_18252.integral_spatial_expected_overlappingBurstCount`; the repaired exact
  expectation $\mathbb{E}[L] = \sum_{\nu=1}^T P_{\mathrm{t}}(\nu)$ is proved in
  `Papers.arxiv_2411_18252.expected_maxRunLength_eq_sum_deMoivreCCDF` and
  `Papers.arxiv_2411_18252.integral_spatial_expected_maxRunLength_eq_sum`; Corollary 1's infinite
  moment sum $\sum_{l=1}^\infty \zeta(l)$ is proved in
  `Papers.arxiv_2411_18252.tendsto_sum_moments_atTop` and
  `Papers.arxiv_2411_18252.tendsto_sum_trueCondDetectionMoments_atTop`; Theorem 3 and
  Sections IV–V do not depend on the erroneous closed form).
* **Lemma 3, Equation (8) (`main.tex:336`, `arXiv:2411.18252v1`)** and
  **Appendix C (`main.tex:634`, `arXiv:2411.18252v1`)** (unrestricted
  $\theta \in (0, 2\pi)$, $x \in (0, \infty)$, and $\alpha \le 2$):
  Refuted statement: convergence and evaluation of $\zeta(l) = \mathbb{E}[P_{\mathrm{d}}^l]$
  by integrating $(1 - \exp(-\delta\lambda \int_{a_i}^{b_i}(1 - \mathcal{T}_{z,x}^l)\,dz))$ over
  $x \in (0, \infty)$ and $\theta \in (0, 2\pi)$ for arbitrary $\alpha$ (including the Section V
  benchmark $\alpha = 2$).
  Disproof & witness theorems:
  `Papers.arxiv_2411_18252.not_integrableOn_one_sub_egoStreetKernel_of_le_one`,
  `Papers.arxiv_2411_18252.not_integrableOn_one_sub_singleStreetPGFL_of_le_two`,
  `Papers.arxiv_2411_18252.benchmark_eq8_radial_diverges`,
  `Papers.arxiv_2411_18252.not_integrableOn_plcp_prod_of_pos`,
  `Papers.arxiv_2411_18252.not_integrableOn_plcp_theta_of_two_lt`,
  `Papers.arxiv_2411_18252.plcpStreetMomentFactor_eq_one_of_pos`, and
  `Papers.arxiv_2411_18252.benchmark_eq8_fails_at_alpha_two`.
  Downstream results not formalized (depend on refuted literal Equation (8)): None (all
  downstream moment and tracking theorems in Theorem 3, Section IV, and Section V are proved on
  the genuine 1D PPP + 2D PLCP model `(SpatialOmega, spatialProb, spatialCondDetectionProb)` and
  `Papers.arxiv_2411_18252.trueCondDetectionMoment`, via
  `Papers.arxiv_2411_18252.integral_spatialCondDetectionProb_pow_eq`, while the restricted
  $\alpha > 2$ active-cone Equation (8) integral is proved in
  `Papers.arxiv_2411_18252.plcpActiveConeMomentFactor_pos_and_lt_one`).
* **Lemma 1 (`main.tex:243`, `arXiv:2411.18252v1`)** and
  **Appendix A (`main.tex:591`, `arXiv:2411.18252v1`)** (unrestricted
  $0 < \theta \le \pi/2$):
  Refuted statement: $a = d\sin(\theta - \Omega/2)/\sin(\Omega/2)$ (minimum) and
  $b = d\sin(\Omega/2)/\sin(\theta - \Omega/2)$ (maximum) hold as ordered positive bounds across
  all $0 < \theta \le \pi/2$.
  Disproof & witness theorems:
  `Papers.arxiv_2411_18252.lemma1_unrestricted_counterexample`,
  `Papers.arxiv_2411_18252.maxInterferenceDist_lt_minInterferenceDist_of_beamwidth_lt`,
  `Papers.arxiv_2411_18252.benchmark_counterexample_lemma1_order`,
  `Papers.arxiv_2411_18252.minInterferenceDist_neg_and_maxInterferenceDist_neg_of_lt_half_beamwidth`,
  and `Papers.arxiv_2411_18252.benchmark_counterexample_lemma1_neg`.
  Downstream results not formalized (depend on unrestricted Lemma 1): None (the
  exact active interval $\Omega/2 < \theta < \Omega$ is characterized in
  `Papers.arxiv_2411_18252.pos_and_minInterferenceDist_lt_maxInterferenceDist_iff` and
  `Papers.arxiv_2411_18252.active_interference_dist_chain`).

## Formalization Notes

The notes below document mathematical discrepancies, analytical counterexamples, and repaired
constructions identified during the Lean 4 formalization of Gourab Ghatak, *"Target Tracking:
Statistics of Successive Successful Target Detection in Automotive Radar Networks"*,
`arXiv:2411.18252v1` (submitted November 6, 2025; updated November 7, 2025).

---

### 1. Theorem 2 and Appendix E: Expected Maximum Run Length vs. Truncated Initial Run-Length Sum

* **Source location (`arXiv:2411.18252v1`)**:
  Section II-D (`main.tex:270`), Section III, Theorem 2 (`main.tex:350`, lines 349–352),
  Corollary 1 (`main.tex:357`), and Appendix E (`main.tex:706`, lines 694–711).
* **Compiled source statement**:
  In Section II-D (line 270), $L$ is defined as *"the maximum run length of detection successes in a
  block for the ego radar, i.e., it is the largest number $L \in [0, T]$, such that the ego radar
  experiences $L$ consecutive successful target detection"*, and Theorem 1 (Equation (7)) derives its
  conditional complementary cumulative distribution function
  $F_L(\nu) = \mathbb{P}(L \ge \nu \mid \Phi)$ via de Moivre's formula.
  The second clause of Theorem 2 (line 350) states that *"the expected tracking length is
  $\mathbb{E}[L] = \sum_{l=1}^T \zeta(l) - T\zeta(T + 1)$"*, derived in Appendix E (lines 706–710)
  by writing
  $$\mathbb{E}[L] = \mathbb{E}\left[\sum_{l=0}^T l P_{\mathrm{d}}^l (1 - P_{\mathrm{d}})\right] = \mathbb{E}\left[\sum_{l=1}^T P_{\mathrm{d}}^l - T P_{\mathrm{d}}^{T+1}\right] = \sum_{l=1}^T \zeta(l) - T\zeta(T + 1).$$
* **Mathematical analysis**:
  For $T \ge 1$ i.i.d. Bernoulli trials with conditional success probability $P_{\mathrm{d}} \in (0, 1]$,
  the quantity $P_{\mathrm{d}}^l (1 - P_{\mathrm{d}})$ is the probability of observing an *initial*
  run of $l$ consecutive successes starting at slot 1 followed immediately by a failure at slot
  $l + 1$, rather than the probability mass $\mathbb{P}(L = l \mid \Phi)$ of the maximum run length
  $L$ across the entire $T$-slot block. Moreover, for a finite block of $T$ slots, the initial
  success run length $L_{\mathrm{init}} \in \{0, \dots, T\}$ has probability mass $P_{\mathrm{d}}^T$
  (not $P_{\mathrm{d}}^T (1 - P_{\mathrm{d}})$) at the boundary $l = T$, so
  $\mathbb{E}[L_{\mathrm{init}} \mid \Phi] = \sum_{l=0}^{T-1} l P_{\mathrm{d}}^l (1 - P_{\mathrm{d}}) + T P_{\mathrm{d}}^T = \sum_{l=1}^T P_{\mathrm{d}}^l$.
  Meanwhile, for the maximum run length $L$ defined on line 270, the non-negative integer tail-sum
  identity gives
  $$\mathbb{E}[L \mid \Phi] = \sum_{\nu=1}^T \mathbb{P}(L \ge \nu \mid \Phi) = \sum_{\nu=1}^T F_L(\nu), \qquad \mathbb{E}[L] = \sum_{\nu=1}^T \mathbb{E}[F_L(\nu)] = \sum_{\nu=1}^T P_{\mathrm{t}}(\nu).$$
  Because $L_{\mathrm{init}}(\omega) \le L(\omega)$ pointwise for every $T$-slot outcome sequence
  $\omega$, we have
  $$\sum_{l=1}^T P_{\mathrm{d}}^l - T P_{\mathrm{d}}^{T+1} < \sum_{l=1}^T P_{\mathrm{d}}^l = \mathbb{E}[L_{\mathrm{init}} \mid \Phi] \le \mathbb{E}[L \mid \Phi] = \sum_{\nu=1}^T F_L(\nu)$$
  strictly whenever $T \ge 1$ and $P_{\mathrm{d}} > 0$. In particular, for $T = 1$,
  $\mathbb{E}[L \mid \Phi] = P_{\mathrm{d}}$ and $\mathbb{E}[L] = \zeta(1)$, whereas
  $\sum_{l=1}^1 \zeta(l) - 1 \cdot \zeta(2) = \zeta(1) - \zeta(2) < \zeta(1)$ for any network with
  $\zeta(2) = \mathbb{E}[P_{\mathrm{d}}^2] > 0$.
* **Lean 4 counterexamples and amended theorems (`TrackingStats.lean`, `FrameDesign.lean`)**:
  * **Counterexamples on genuine carriers**:
    `Papers.arxiv_2411_18252.theorem2_clause2_counterexample`,
    `Papers.arxiv_2411_18252.paperExpectedTrackingLength_lt_expected_maxRunLength`,
    `Papers.arxiv_2411_18252.expected_maxRunLength_one`,
    `Papers.arxiv_2411_18252.integral_paperExpectedTrackingLength_lt_expected_maxRunLength`, and
    `Papers.arxiv_2411_18252.integral_spatial_paperExpectedTrackingLength_lt_expected_maxRunLength`
    prove that for every $T \ge 1$, the stated formula `paperExpectedTrackingLength T ζ` is
    strictly smaller than the true expected maximum run length under the genuine PLCP spatial
    probability measure `spatialProb`.
  * **Amended statements**:
    1. `Papers.arxiv_2411_18252.expected_maxRunLength_eq_sum_deMoivreCCDF` and
       `Papers.arxiv_2411_18252.integral_spatial_expected_maxRunLength_eq_sum` prove the exact
       expectation of the maximum run length $L$:
       $\mathbb{E}[L \mid P_{\mathrm{d}}] = \sum_{\nu=1}^T F_L(T, \nu, P_{\mathrm{d}})$ and
       $\mathbb{E}[L] = \sum_{\nu=1}^T P_{\mathrm{t}}(\nu)$.
    2. `Papers.arxiv_2411_18252.expected_initialRunLength` and
       `Papers.arxiv_2411_18252.integral_expected_initialRunLength` prove that the expected
       initial run length $L_{\mathrm{init}}$ starting at slot 1 is $\sum_{l=1}^T \zeta(l)$, and
       `Papers.arxiv_2411_18252.tendsto_sum_moments_atTop` /
       `Papers.arxiv_2411_18252.tendsto_sum_trueCondDetectionMoments_atTop` prove Corollary 1
       ($\lim_{T \to \infty} \sum_{l=1}^T \zeta(l) = \sum_{l=1}^\infty \zeta(l)$).
    3. `Papers.arxiv_2411_18252.sum_mul_pow_mul_one_sub_eq` and
       `Papers.arxiv_2411_18252.integral_sum_mul_pow_mul_one_sub_eq` prove the exact algebraic and
       expectation identities computed in Appendix E:
       $\mathbb{E}[\sum_{l=0}^T l P_{\mathrm{d}}^l (1 - P_{\mathrm{d}})] = \sum_{l=1}^T \zeta(l) - T\zeta(T + 1)$.

---

### 2. Lemma 1 and Appendix A: Active Angular Sub-interval for Positive Ordered Interference Distances $0 < a < b$

* **Source location (`arXiv:2411.18252v1`)**:
  Section II-C, Lemma 1 (`main.tex:243`, lines 242–252) and Appendix A (`main.tex:591`,
  lines 591–609).
* **Compiled source statement**:
  Lemma 1 states that for a line $L$ characterized by $(r, \theta)$ with $0 < \theta \le \frac{\pi}{2}$
  that intersects $L_0$ at a distance $d$ from the ego radar, the minimum ($a$) and maximum ($b$)
  distances of the interfering radars from the point of intersection are
  $$a = \frac{d \sin(\theta - \Omega/2)}{\sin(\Omega/2)}, \qquad b = \frac{d \sin(\Omega/2)}{\sin(\theta - \Omega/2)}.$$
* **Mathematical analysis**:
  In Appendix A (Fig. 12 `Calculations.png`, lines 593–609), $a$ and $b$ are obtained by applying
  the Law of Sines to triangles $OAG$ and $OBG$ with intersection distance $OG = d > 0$, interior
  angle $\angle OGA = \pi - \theta$, and radar beam half-angle $\frac{\Omega}{2}$. Because the two
  expressions satisfy $a \cdot b = d^2$, the positive interval ordering $0 < a < b$ holds if and
  only if $0 < \sin(\theta - \Omega/2) < \sin(\Omega/2)$. For $0 < \theta \le \frac{\pi}{2}$ and
  $0 < \Omega \le \frac{\pi}{2}$, this holds strictly on the angular sub-interval
  $\frac{\Omega}{2} < \theta < \Omega$:
  * When $\Omega < \theta \le \frac{\pi}{2}$ (with $0 < \Omega < \frac{\pi}{2}$), one has
    $\sin(\theta - \Omega/2) > \sin(\Omega/2) > 0$, so $0 < b < d < a$ (the formula for $b$ is
    strictly smaller than the formula for $a$).
  * When $0 < \theta < \frac{\Omega}{2}$, one has $\sin(\theta - \Omega/2) < 0 < \sin(\Omega/2)$, so
    both $a < 0$ and $b < 0$ (and at $\theta = \frac{\Omega}{2}$, the denominator $\sin(\theta - \Omega/2)$
    of $b$ vanishes).
* **Lean 4 counterexamples and amended theorems (`SectorGeometry.lean`)**:
  * **Counterexamples on genuine carriers**:
    `Papers.arxiv_2411_18252.lemma1_unrestricted_counterexample`,
    `Papers.arxiv_2411_18252.maxInterferenceDist_lt_minInterferenceDist_of_beamwidth_lt`, and
    `Papers.arxiv_2411_18252.benchmark_counterexample_lemma1_order` verify on the Section V
    parameters ($d = 15\,\text{m}$, $\Omega = \frac{\pi}{18}$ i.e. $10^\circ$,
    $\theta = \frac{\pi}{4} \in (0, \frac{\pi}{2}]$) that $b < a$.
    `Papers.arxiv_2411_18252.minInterferenceDist_neg_and_maxInterferenceDist_neg_of_lt_half_beamwidth`
    and `Papers.arxiv_2411_18252.benchmark_counterexample_lemma1_neg` verify at $d = 15\,\text{m}$,
    $\Omega = \frac{\pi}{3}$, and $\theta = \frac{\pi}{12} \in (0, \frac{\pi}{2}]$ that $a < 0$ and
    $b < 0$.
  * **Amended statements**:
    `Papers.arxiv_2411_18252.lawOfSines_minInterferenceDist_iff` and
    `Papers.arxiv_2411_18252.lawOfSines_maxInterferenceDist_iff` formalize the exact Law-of-Sines
    identities in triangles $OAG$ and $OBG$, and `Papers.arxiv_2411_18252.active_interference_dist_chain`
    together with `Papers.arxiv_2411_18252.pos_and_minInterferenceDist_lt_maxInterferenceDist_iff`
    prove that $0 < a < d < b$ holds if and only if $\frac{\Omega}{2} < \theta < \Omega$.

---

### 3. Lemma 3 (Equation (8)) and Appendix C: Equation (8) Divergence and Genuine 1D PPP + 2D PLCP Spatial Moments

* **Source location (`arXiv:2411.18252v1`)**:
  Section II-C, Equations (2)–(3) (`main.tex:231`), Section III, Lemma 3 (`main.tex:336`,
  Equation (8)), Appendix C (`main.tex:634`, lines 634–660), and Section V Table I / benchmark
  ($\alpha = 2$, $\Omega = 10^\circ$, $R = 15\,\text{m}$).
* **Mathematical analysis**:
  In Equation (8), the ego-street PGFL replaces the bounded forward radar range $(0, R]$ with
  $(0, \infty)$, and the intersecting-street PGFL integrates the inner factor
  $1 - \exp(-\delta\lambda \int_{a_i}^{b_i} (1 - \mathcal{T}_{z,x}^l)\,dz)$ over
  $x \in (0, \infty)$ and $\theta \in (0, 2\pi)$ using the Lemma 1 limits $a_i, b_i$. Three analytical
  issues arise in the written integral:
  1. **Ego-street integrability requires $\alpha > 1$**: on $(0, \infty)$,
     $1 - \mathcal{T}_z^l = 1 - (1 + \gamma R^{2\alpha} z^{-\alpha})^{-l} \sim l\gamma R^{2\alpha} z^{-\alpha}$
     as $z \to \infty$, which is integrable on $(0, \infty)$ iff $\alpha > 1$
     (`egoStreetMomentFactor_pos` vs. `not_integrableOn_one_sub_egoStreetKernel_of_le_one`).
  2. **Radial divergence for $0 < \alpha \le 2$ (including $\alpha = 2$)**: along every active angle
     $\theta \in (\Omega/2, \Omega)$, the segment length $b_i - a_i$ grows linearly in $x$ while
     $w(x, z, \theta) = \Theta(x)$, so the inner exponent scales as $x^{1 - \alpha}$ as $x \to \infty$,
     making $1 - \mathrm{singleStreetPGFL}$ of order $x^{1-\alpha}$ and non-integrable on $(0, \infty)$
     for all $0 < \alpha \le 2$ (`not_integrableOn_one_sub_singleStreetPGFL_of_le_two`,
     `benchmark_eq8_radial_diverges`, `benchmark_eq8_fails_at_alpha_two`).
  3. **Full-circle angular divergence on $(0, 2\pi)$ for all $\alpha > 0$**: across $\theta \in (0, 2\pi)$,
     $\sin(\theta - \Omega/2)$ changes sign outside $(\Omega/2, \Omega)$ and vanishes near
     $\theta = \Omega/2$ and $\theta = \pi + \Omega/2$; in `Eq8Divergence.lean`,
     `not_integrableOn_plcp_prod_of_pos`, `not_integrableOn_plcp_theta_of_two_lt`, and
     `plcpStreetMomentFactor_eq_one_of_pos` prove that the literal $(0, 2\pi)$ Bochner integral in
     Equation (8) diverges for every $\alpha > 0$ (evaluating to $0$ in Bochner conventions and
     collapsing `plcpStreetMomentFactor` to $1$).
* **Lean 4 genuine spatial model and repairs (`PLCPModel.lean`, `SpatialMoments.lean`, `Eq8Divergence.lean`)**:
  1. **Genuine 1D PPP + 2D PLCP construction (`PLCPModel.lean`, `SpatialMoments.lean`)**:
     Using `TauCeti` Poisson random measures (`Measure.poissonLaw`, `plcpCondKernel`,
     `spatialPLCPMeasure`) and the bounded double-conic interference region `doubleConicRegion` of
     radius $R$, `spatialCondDetectionProb` defines $P_{\mathrm{d}}(\omega)$ directly on
     `(SpatialOmega, spatialProb)`. Theorem `Papers.arxiv_2411_18252.integral_spatialCondDetectionProb_pow_eq`
     proves $\mathbb{E}[P_{\mathrm{d}}^l] = \mathrm{trueCondDetectionMoment}\,l$ unconditionally
     for every $\alpha \in \mathbb{R}$ (including $\alpha = 2$), with
     `trueCondDetectionMoment_pos_and_le_one` and `trueCondDetectionMoment_lt_one`
     ($0 < \mathrm{trueCondDetectionMoment} < 1$).
  2. **Repaired Equation (8) on the active cone (`Eq8Divergence.lean`)**:
     For $\alpha > 2$, restricting Equation (8) to the active cone $\theta \in (\Omega/2, \Omega)$
     (`plcpActiveConeMomentFactor`) yields an integrable double integral and a genuine factor
     strictly in $(0, 1)$ (`integrableOn_one_sub_singleStreetPGFL_prod_of_two_lt`,
     `plcpActiveConeMomentFactor_pos_and_lt_one`, `benchmark_activeCone_alpha_three`).

---

### 4. Minor Typographical and Parameter Notes (`arXiv:2411.18252v1`)

1. **Line-process intensity factor $2\lambda_{\mathrm{L}}$ vs. $\lambda_{\mathrm{L}}$ and Law-of-Cosines exponent in Lemma 3 vs. Appendix C**:
   In Lemma 3 (line 341, Equation (8)), the intersecting-street Poisson line Cox process term carries
   a factor of $2\lambda_{\mathrm{L}}$ in the exponent, whereas the final display of Appendix C
   (line 656) writes $\lambda_{\mathrm{L}}$. In addition, Lemma 3 (line 343) defines
   $w^2(x, z, \theta) = x^2 + z^2 + 2xz\cos\theta$, whereas Appendix C (line 659) writes
   $w(x, z, \theta) = x^2 + z^2 + 2xz\cos\theta$ without the square exponent. Both
   `Papers.arxiv_2411_18252.intersectingStreetDistSq` ($w^2$) and
   `Papers.arxiv_2411_18252.intersectingStreetDist` ($w$) are defined in `SectorGeometry.lean`, and
   both `Papers.arxiv_2411_18252.condDetectionMoment` ($2\lambda_{\mathrm{L}}$) and
   `Papers.arxiv_2411_18252.condDetectionMomentAppendixC` ($\lambda_{\mathrm{L}}$) are formalized
   and linked via `Papers.arxiv_2411_18252.condDetectionMoment_eq_appendixC_two_mul`.
2. **Illustrative block counts in Section V-D (`main.tex` line 511) vs. Table II**:
   In Section V-D (line 511), the prose cites illustrative latency figures of $10\,\text{ms}$ for
   lane change assist and $1\text{--}3\,\text{ms}$ for automatic emergency braking, and then reports
   $K = 50$ blocks and $k = 15$ blocks for $T = 20$ slots and pulse width $W = 200\,\mu\text{s} = 0.2\,\text{ms}$
   ($T W = 4\,\text{ms}$ per block). Under Equation (11) ($N = \lfloor T_{\mathrm{L}} / (T W) \rfloor$),
   $K = 50$ blocks corresponds to $T_{\mathrm{L}} = 200\,\text{ms}$
   (`Papers.arxiv_2411_18252.accessBlockCount_laneChange_200ms`, matching the $50\text{--}200\,\text{ms}$
   scale of Table II) and $k = 15$ blocks corresponds to $T_{\mathrm{L}} = 60\,\text{ms}$
   (`Papers.arxiv_2411_18252.accessBlockCount_aeb_60ms`, matching the $50\,\text{ms}$ scale of Table II),
   whereas $T_{\mathrm{L}} = 10\,\text{ms}$ gives $\lfloor 10 / 4 \rfloor = 2$ blocks
   (`Papers.arxiv_2411_18252.accessBlockCount_10ms`).
3. **Radar sector half-angle convention in Definition 1 vs. Lemma 1 and Appendix A (`Calculations.png`)**:
   Definition 1 (`main.tex`, lines 211–222) defines $\mathcal{R}^{\pm}_{(x,y)}$ using the
   inner-product threshold $> \cos\Omega$, corresponding to half-angle $\Omega$, whereas Lemma 1
   (lines 246–247), Appendix A (lines 597–609), and Fig. 12 (`Calculations.png`) label the
   half-angle as $\Omega / 2$. Both are preserved verbatim (`radarSectorPos`/`radarSectorNeg` with
   `Real.cos Ω`, and `minInterferenceDist`/`maxInterferenceDist` with `Ω / 2`), and
   `Papers.arxiv_2411_18252.mem_doubleConicRegion_zero_planarLineParam_iff` proves the exact
   equivalence between `doubleConicRegion 0 θ Ω_half R` and the Lemma 1 limits evaluated at
   `2 * Ω_half`.

## Source & Attribution

* **Title**: Target Tracking: Statistics of Successive Successful Target Detection in Automotive Radar Networks
* **Author**: Gourab Ghatak
* **Copyright**: Copyright © 2025 Gourab Ghatak (retained under the Creative Commons Attribution 4.0 International license)
* **Source**: https://arxiv.org/abs/2411.18252 (`arXiv:2411.18252v1`, submitted November 6, 2025; updated November 7, 2025)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/; full legal code at https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: The original work is licensed under CC BY 4.0 on an "as-is" and "as-available" basis without warranties or conditions of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2411_18252.lean` and `Papers/arxiv_2411_18252/*.lean`) and companion documentation (`Papers/arxiv_2411_18252/README.md`) constitute an AI-generated formalization adapted from the source preprint `arXiv:2411.18252v1` by translating and formalizing its mathematical definitions, theorem statements, and proofs in Lean 4 (and documenting statement repairs in `## Formalization Notes`). No endorsement by or affiliation with the original author or copyright holder is implied.

## Verification Summary

Every sound mathematical definition, lemma, theorem, corollary, and analytical remark in the
compiled TeX source of `arXiv:2411.18252v1` is formalized and proved in
`namespace Papers.arxiv_2411_18252` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). For the three source claims documented in `## Refuted Key Results` and
`## Formalization Notes`, formal counterexamples, standing-hypothesis non-vacuity witnesses, and
repaired statements on the genuine 1D PPP + 2D PLCP spatial model are proved under standard Lean
axioms. In `FrameDesign.lean`, the analytical Section V-E models (`E1-PLCP` and
`E2-PLCP`/`E-BLCP`), Section V-D latency block counts, and Section V system benchmark parameters
underlying the empirical simulation plots and runtime table (Table III) are likewise formalized.

## Section-to-Module Mapping

| Paper Section / Appendix | Formalized Content | Lean 4 Module |
|:--- |:--- |:--- |
| Section II-A, II-C & Appendix A | Street line geometry $\mathcal{D} = [0, 2\pi) \times (0, \infty)$, normal and boresight vectors, Law-of-Cosines distance $w(x,z,\theta)$, radar sectors $\mathcal{R}^+_{(x,y)}$ and $\mathcal{R}^-_{(x,y)}$ (Definition 1), double-conic mutual interference region $\mathcal{DC}(r_0)$ and interfering set $\Phi_{\mathrm{I}}$ (Equations (2)–(3)), and intersecting-street interference bounds $a, b$ via the Law of Sines (Lemma 1 & Appendix A) | `Papers/arxiv_2411_18252/SectorGeometry.lean` |
| Section II-D (Def. 3), Section III (Theorem 1) & Appendix D | Discrete $T$-slot detection outcome space `Fin T → Bool`, contiguous burst events $E_{[t_1, t_2]}$ and temporal correlation, maximum run length $L$ and tracking event $L \ge \nu$ (Definition 3), and de Moivre's conditional CCDF formula $F_L(\nu)$ (Theorem 1 & Appendix D) | `Papers/arxiv_2411_18252/RunLength.lean` |
| Section III (Theorems 2–3, Corollary 1) & Appendix E | Expected number of successful tracking events $(T - \nu + 1)\zeta(\nu)$, disproof of Theorem 2 Clause 2 and exact maximum run-length expectation $\mathbb{E}[L] = \sum_{\nu=1}^T P_{\mathrm{t}}(\nu)$ (Theorem 2, Corollary 1 & Appendix E), tracking meta-distribution $\mathcal{M}_B(\nu, \beta)$, and unconditional tracking probability $P_{\mathrm{t}} = \mathbb{E}[F_L(\nu)]$ (Theorem 3, Equation (10)) | `Papers/arxiv_2411_18252/TrackingStats.lean` |
| Section II-A, II-C & III-C | Genuine 1D Poisson point process on the ego street and Cox-directed 2D Poisson line Cox process (PLCP) built on `TauCeti` Poisson random measures and kernels (`SpatialOmega`, `spatialProb`) | `Papers/arxiv_2411_18252/PLCPModel.lean` |
| Section II-B, II-D (Def. 2), Section III (Lemma 2, Remarks 1–3) & Appendix B | Reflected target power and SINR (Equation (1) & Equation (14)), slot detection event $\xi \ge \gamma$ (Definition 2), conditional detection probability $P_{\mathrm{d}}$ under Swerling-I RCS and Rayleigh fading (Lemma 2 & Appendix B), noise-limited and interference-dominated regimes (Remark 1), block-ALOHA vs. slot-ALOHA persistence (Remark 2), shadow-fading extension (Remark 3, Equation (6)), and interference kernels | `Papers/arxiv_2411_18252/SignalDetection.lean` |
| Section III (Lemma 3 Spatial Repair) | Spatial conditional detection probability `spatialCondDetectionProb` on `SpatialOmega`, Laplace functional proof of `integral_spatialCondDetectionProb_pow_eq` matching `trueCondDetectionMoment` for all $\alpha \in \mathbb{R}$ | `Papers/arxiv_2411_18252/SpatialMoments.lean` |
| Section III (Lemma 3 Eq. (8)) & Appendix C | Literal Lemma 3 Equation (8) / Appendix C formulas, radial divergence disproof for $\alpha \le 2$ (including benchmark $\alpha = 2$), full-circle $(0, 2\pi)$ angular divergence for all $\alpha > 0$, and convergent $\alpha > 2$ active-cone factor `plcpActiveConeMomentFactor` | `Papers/arxiv_2411_18252/Eq8Divergence.lean` |
| Section IV & Section V | Latency-deadline block count $N = \lfloor T_{\mathrm{L}} / (T W) \rfloor \le \lfloor T_{\mathrm{L}} / (\nu W) \rfloor$ (Equations (11)–(12)), multi-block access probability $1 - (1 - \delta)^N$ and QoS service tracking probability, spatial expectation factorization on `(SpatialOmega, spatialProb)`, Remark 4 ($N = 1$ at $\delta = 1$), Remark 5 (finite search optimality), inhomogeneous E1-PLCP and E2-PLCP models (Section V-E), and joint physical benchmark verification (Section V) | `Papers/arxiv_2411_18252/FrameDesign.lean` |
| Umbrella Re-export | Top-level paper entry point re-exporting all 8 modules | `Papers/arxiv_2411_18252.lean` |
