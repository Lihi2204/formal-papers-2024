# Fine Grained Analysis and Optimization of Large Scale Automotive Radar Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohammad Taha Shah, Gourab Ghatak, and Shobha Sundar Ram, *"Fine Grained
Analysis and Optimization of Large Scale Automotive Radar Networks"* (`arXiv:2412.00441v1`,
`cs.IT` / `eess.SP` / `math.IT`, 2024; source file `main.tex`). All
declarations reside inside `namespace Papers.arxiv_2412_00441`, exported by
[`Papers.arxiv_2412_00441`](Papers/arxiv_2412_00441/), and every theorem is verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Fine Grained Analysis and Optimization of Large Scale Automotive Radar Networks*
- **Author(s)**: Mohammad Taha Shah, Gourab Ghatak, Shobha Sundar Ram
- **Copyright**: Copyright © 2024 Mohammad Taha Shah, Gourab Ghatak, Shobha Sundar Ram (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.00441 (`arXiv:2412.00441v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Overview

- **Axioms**: Every theorem in `Papers.arxiv_2412_00441` compiles under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.
- **Analytical Scope**: All mathematical definitions, geometric constructions, lemmas, theorems,
  remarks, and corollaries in Sections 2–4 and Appendix A, together with the analytical bounds and
  optimization results of Section 5 (expected detection lower bound, range monotonicity, beamwidth
  optimization existence, mean local delay Jensen lower bound, and transmit-probability
  optimization existence), are formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib`
  measure-theoretic, stochastic-geometry, and moment-problem carriers. For Section 4.3, the
  formalization proves the `charFun` imaginary-moment link, $L^1$ `charFunDensity` CDF inversion,
  Chebyshev–Markov bounds, and infinite Hausdorff existence/uniqueness (without asserting the
  background half-line improper principal-value Gil–Pelaez integral).
- **Empirical Simulation Plots & Prose Sections**: Section 5 (`main.tex:728–857`) also includes
  numerical evaluation plots (`Fig. 4`–`Fig. 8`) generated from simulation parameters at
  `main.tex:730`, and Section 6 (`main.tex:858–864`) is conclusion prose containing no formal
  mathematical claims.
- **Verified Source Discrepancies**: Several literal printed equations in `arXiv:2412.00441v1`
  contain algebraic, integration-limit, parenthesization, or omitted-hypothesis discrepancies
  (summarized below and documented with Lean witness theorems and repaired statements in
  [Formalization Notes](#formalization-notes)):
  - Missing `4π` in the single-interferer display (`main.tex:319` vs. `323, 330`).
  - Unstated substitution $u = r/\sin\theta$, omitted $u > R$ cap, and boundary cases in Lemma 1
    (`eq:lengthofline`, Eq. (4), `main.tex:388–413`).
  - Omitted $[\pi - \alpha_{\mathrm{n}}, \pi]$ branch and swapped outer/inner $\mathrm{d}r$
    limits in Theorem 1 (`th:theo1`, `main.tex:457–461`).
  - Case 2, Case 5, Case 6 sign/limit discrepancies, omitted narrow-beam condition
    $R\sin\Omega \le R_g\cos\Omega$, and ambiguous $\pm$ root selection in Theorem 2 /
    `eq:len_blcp` / Eq. (5) and Appendix A (`main.tex:418–436, 533–536, 878–913`).
  - Missing outer parentheses in `eq:eq_md2` (`main.tex:560–561`), missing exponent $b$ in the
    Lemma 3/4 proof displays (`main.tex:582, 605`), and lower limit $\int_R^{R_{\mathrm{B}}}$ /
    exponent $n_{\mathrm{B}}$ in Corollary 1 `eq:cor_2` (`main.tex:632–636`).
  - Omitted `1/2` factor and reciprocal $x_0^{-1}$ typo for $x_0^-$ in Chebyshev–Markov
    reconstruction (`main.tex:716, 723`).

## Module Map & Source Correspondence

| Module | Source Sections & Labels | Key Lean Declarations |
| :--- | :--- | :--- |
| [NetworkGeometry.lean](Papers/arxiv_2412_00441/NetworkGeometry.lean) | Sec. 2.1, Sec. 2.2 (`def:def_1`, `def:def_2`), Sec. 2.4 | `mem_carrier_needleOrientedLine_iff`, `radarSectorPlus`, `radarSectorMinus`, `isMutuallyInterfering`, `yAxisIntercept`, `intersectionOffset`, `linePointAtOffset`, `interferingDistance` |
| [ForwardTargetSector.lean](Papers/arxiv_2412_00441/ForwardTargetSector.lean) | Sec. 3.1 (`def:def_3`, exact chord length) | `forwardTargetSector`, `volume_forwardTargetSector`, `lineSegmentLengthInSector`, `hausdorffMeasure_carrier_inter_forwardTargetSector`, `exactSectorChordLength`, `lineSegmentLengthInSector_eq_exact` |
| [SectorChordCases.lean](Papers/arxiv_2412_00441/SectorChordCases.lean) | Sec. 3.1 Lemma 1 (`le:lemma_2`, `eq:lengthofline`, Eq. (4)) | `paperAlphaN`, `paperCosAlphaM`, `paperPiecewiseLineLength`, `lineSegmentLengthInSector_eq_paperPiecewiseLineLength`, `lemma1_omitted_cap_counterexample` |
| [BinomialLineGeometry.lean](Papers/arxiv_2412_00441/BinomialLineGeometry.lean) | Sec. 2.1 (BLP), Sec. 3.2 Lemma 2 (`le:radial_d`, `eq:lemm_3`) | `blpDomain`, `blpLineMeasure`, `IsBinomialLineProcess`, `diskChordLength`, `blpExpectedDiskLength`, `blp_expected_disk_length`, `blpRadialLineDensity`, `blp_radial_line_density_eq_deriv`, `blpPlanarDensity` |
| [BinomialSectorDefs.lean](Papers/arxiv_2412_00441/BinomialSectorDefs.lean) | Sec. 3.2 Thm. 2 & App. A (Defs & Cases 1, 3, 4) | `blpSectorLengthIntegral`, `blpIntersectYA`, `blpIntersectYB`, `blpIntersectYCPlus`, `blpIntersectYCMinus`, `blpSectorLengthClosedForm`, `blpSectorLengthIntegral_eq_case{1,4,3}` |
| [BinomialSectorCases.lean](Papers/arxiv_2412_00441/BinomialSectorCases.lean) | Sec. 3.2 Thm. 2 (`th:theo2`, `eq:len_blcp`, Eq. (5)) & App. A (`pr:thm_2`) | `blpSectorLengthIntegral_eq_case{2,5,6}_repaired`, `blpSectorLengthIntegral_eq_closedForm`, `blpCase2_literal_discrepancy`, `blpCase5_literal_*`, `blpCase6_wide_beam_reentry_witness`, `blpCase6_literal_discrepancy` |
| [BinomialTargetCount.lean](Papers/arxiv_2412_00441/BinomialTargetCount.lean) | Sec. 3.2 (`def:def_3`, `eq:n_R`, `th:theo2`) | `radarSector`, `radarSector_eq_forwardTargetSector`, `integral_radarSector_blpPlanarDensity_eq`, `blpExpectedTargetCount`, `blpExpectedTargetCount_eq`, `blpExpectedTargetCount_eq_closedForm` |
| [PoissonLineSector.lean](Papers/arxiv_2412_00441/PoissonLineSector.lean) | Sec. 2.1 (PLP), Sec. 3.1 (`def:def_3`, `th:theo1`, `rem:remark_1`) | `plpDomain`, `plpLineIntensity`, `IsPoissonLineProcess`, `plpExpectedSectorLength`, `plp_expected_sector_length`, `plp_campbell_expected_sector_length`, `isPalmKernel_plp`, `plpExpectedTargetCount`, `theo1_literal_*` |
| [SignalFractionBasics.lean](Papers/arxiv_2412_00441/SignalFractionBasics.lean) | Sec. 2.3 (`eq:eq_sf`), Sec. 4.1 (`eq:eq_md`, `eq:eq_md2`), Sec. 4.2 | `antennaGainFactor`, `signalPower`, `singleInterfererPower`, `sirRatio`, `signalFraction`, `betaSFPrime`, `condSuccessFactor`, `condSuccessProbFinite`, `prob_signalFraction_gt_eq_condSuccessProbFinite`, `metaDistCCDF`, `plcpInterferingDist`, `blcpInterferingDist` |
| [PoissonVehicleMoments.lean](Papers/arxiv_2412_00441/PoissonVehicleMoments.lean) | Sec. 4.2 (1D vehicle PPP exponential moments) | `egoFinSet`, `lineVehicleLaw`, `poisson_1d_{complex,real}_moment`, `poisson_1d_complex_moment_of_lt_one`, `egoStreet_{complex,real}_moment`, `egoStreet_complex_moment_of_lt_one`, `lineVehicle_{complex,real}_moment`, `lineVehicle_complex_moment_of_lt_one`, `intervalIntegrable_condSuccessFactor_rpow_sub` |
| [SignalFractionMoments.lean](Papers/arxiv_2412_00441/SignalFractionMoments.lean) | Sec. 4.2 Lemma 3 (`le:lemm_md1`) | `plpLineIntensity2D`, `plcpIntensity`, `plcpProb`, `plcpCondSuccessProb`, `plcpMomentExpr`, `plcp_moment_eq`, `plcp_moment_eq_of_re_nonneg`, `plcp_real_moment_eq` |
| [BinomialMomentsAndDetection.lean](Papers/arxiv_2412_00441/BinomialMomentsAndDetection.lean) | Sec. 4.2 Lemma 4 (`le:lemm_md2`), Remark 2, Cor. 1 (`eq:cor_1`, `eq:cor_2`) | `blpStreetLaw`, `blpSingleStreetLaw`, `blcpProb`, `blcpCondSuccessProb`, `blcpMomentExpr`, `blcp_moment_eq`, `blcp_moment_eq_of_re_nonneg`, `blcp_real_moment_eq`, `blcp_moment_eq_of_bounded`, `plcp_moment_eq_of_bounded_support`, `plcp_detectionSuccessProb_eq`, `blcp_detectionSuccessProb_eq`, `cor2_literal_*`, `eq_md2_literal_parens_discrepancy` |
| [MetaDistributionReconstruction.lean](Papers/arxiv_2412_00441/MetaDistributionReconstruction.lean) | Sec. 4.3 (`charFun` link & $L^1$ CDF inversion, HMP, CM bounds `eq:eq_sol`) | `logSuccessLaw`, `imagMoment_plcpCondSuccessProb_eq_charFun`, `cdf_logSuccessLaw_eq_integral_charFunDensity`, `truncatedMomentClass`, `cm{Lower,Upper}Bound`, `cmReconstructedCDF`, `markov_two_point_witness`, `cm_reconstructed_half_erratum`, `hausdorff_unique_of_all_moments`, `existsUnique_of_isCompletelyMonotoneSeq` |
| [NetworkOptimization.lean](Papers/arxiv_2412_00441/NetworkOptimization.lean) | Sec. 5.1 (`main.tex:733–773`: detection LB, monotonicity, optimal `Ω*`) | `expectedSuccessfulDetectionsLB`, `plcpDetectionSuccessProb_antitone_R`, `blcpDetectionSuccessProb_antitone_R`, `expectedDetections_radarSector_ge_lb`, `expectedDetections_plp_ge_lb`, `continuousOn_plcpDetectionSuccessProb_omega`, `exists_optimal_beamwidth_plp`, `continuousOn_blpSectorLengthIntegral_omega`, `continuousOn_blcpDetectionSuccessProb_omega`, `exists_optimal_beamwidth_blp` |
| [MeanLocalDelay.lean](Papers/arxiv_2412_00441/MeanLocalDelay.lean) | Remark 2 (`main.tex:614`), Sec. 5.2 (`main.tex:845–856`: mean local delay & `p*`) | `meanLocalDelay`, `meanLocalDelay_eq_integral_inv_effProb`, `meanLocalDelay_ge_inv_prob`, `integrable_plcpCondSuccessProb_inv`, `meanLocalDelay_plcp_eq`, `meanLocalDelay_plcp_ge_inv_prob`, `integrable_blcpCondSuccessProb_inv`, `meanLocalDelay_blcp_eq`, `meanLocalDelay_blcp_ge_inv_prob`, `continuousOn_meanLocalDelay_plcp_p`, `exists_optimal_transmitProb_plcp`, `continuousOn_meanLocalDelay_blcp_p`, `exists_optimal_transmitProb_blcp` |

## Upstream Carrier & Theory Reuse

- **Integral & Stochastic Geometry**: `PaperLib.Geometry.Integral.BuffonNeedle`,
  `PaperLib.Geometry.Integral.DirectionalProjection`,
  `PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic`,
  `PaperLib.Probability.StochasticGeometry.PalmCalculus`, and
  `PaperLib.Probability.PointProcess.KingmanCharacteristic`.
- **Point Processes & Exponential Distributions**:
  `TauCeti.Probability.PointProcess.Poisson.{Basic,Construction,Laplace}`,
  `TauCeti.Probability.Distributions.Exponential.Basic`, and
  `TauCeti.Probability.Distributions.Poisson.Basic`.
- **Characteristic Function Inversion & Hausdorff Moment Problem**:
  `Mathlib.Probability.CDF`, `Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic`,
  `TauCeti.Analysis.Bochner.CharFun.Inversion`, `PaperLib.Probability.Cdf.Basic`, and
  `PaperLib.Analysis.CompletelyMonotone.HausdorffMoment`.

## Formalization Notes

This document records statement discrepancies and formalization notes discovered while
formalizing Mohammad Taha Shah, Gourab Ghatak, and Shobha Sundar Ram, *"Fine Grained Analysis
and Optimization of Large Scale Automotive Radar Networks"* (`arXiv:2412.00441v1`,
`main.tex`). All witness theorems and repaired statements below are
proven in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2412_00441`.

### Summary of Statement Discrepancies

### 1. Missing `4π` Factor in Single-Interferer Display (`main.tex:319` vs. `323, 330`)
- **Compiled source (`Section 2.3`, `main.tex:319`)**: Displays the single-interferer power
  $I_k = P \gamma h_{\mathbf{w}_k} \|\mathbf{w}_k\|^{-\alpha}$, whereas the SIR equation
  (`main.tex:323`), the SF equation `eq:eq_sf` (`main.tex:330`), the conditional success
  derivation (`main.tex:557, 560, 564`), and $\beta'$ in Corollary 1 (`main.tex:638`) all use
  $4\pi \gamma P h_{\mathbf{w}_k} \|\mathbf{w}_k\|^{-\alpha}$.
- **Formalization witness & repair**: `Papers.arxiv_2412_00441.main_tex_319_vs_323_four_pi`
  (`BinomialMomentsAndDetection.lean`) shows the strict discrepancy for positive parameters.
  `singleInterfererPower` (`SignalFractionBasics.lean`) uses $4\pi \gamma P h w^{-\alpha}$ to match
  `eq:eq_sf` and Corollary 1 consistently.

### 2. Lemma 1 Chord Length Regimes and Omitted $u > R$ Cap (`main.tex:388–413`)
- **Compiled source (`Section 3.1`, `le:lemma_2`, `eq:lengthofline`)**:
  1. The lemma states the line is parameterized by $(\theta, r)$, whereas the piecewise formulas
     $p_1$–$p_5$ and boundary expressions $\alpha_{\mathrm{n}}$ and $\cos\alpha_{\mathrm{m}}$
     use the $y$-axis intercept $u = r / \sin\theta$.
  2. For $|\theta - \pi/2| < \Omega$ and
     $R \max(\sin(\theta + \Omega), \sin(\theta - \Omega), \sin\theta) < r < R$, one has
     $u > R(\cos\Omega + |\cot\theta|\sin\Omega) \ge R$; the literal cases in `eq:lengthofline`
     fall through to `0` even though the line meets the circular arc in a chord of length
     $2\sqrt{R^2 - r^2} > 0$.
  3. At degenerate boundaries ($u = R\cos\Omega$, $r = 0$ on open-sector rays
     $\theta \in \{\Omega, \pi - \Omega\}$ where chord length is `0` vs. $p_1 = R$, $r = 0$ on
     $\theta \in (\pi, \pi+\Omega) \cup (2\pi-\Omega, 2\pi)$ where chord length is $R$ vs. `0`,
     and $\theta \in \{0, \pi, \pi/2, 3\pi/2\}$), the literal branches either divide by zero or
     misclassify open-sector intersections.
  4. Case $p_0 = R_{\mathrm{P}}$ (`main.tex:395`) writes $R_{\mathrm{P}}$ for the generic sector
     radius $R$.
- **Formalization witness & repair**: `Papers.arxiv_2412_00441.lemma1_omitted_cap_counterexample`
  (`SectorChordCases.lean`) exhibits $(\Omega, \theta, R, r) = (\pi/3, \pi/3, 1, 9/10)$ where
  `paperPiecewiseLineLength` evaluates to `0` while `lineSegmentLengthInSector` equals
  $2\sqrt{1 - (9/10)^2} > 0$. The total formula `exactSectorChordLength` (`ForwardTargetSector.lean`)
  matches `lineSegmentLengthInSector` for all $(\theta, r)$ (`lineSegmentLengthInSector_eq_exact`),
  and `lineSegmentLengthInSector_eq_paperPiecewiseLineLength` proves exact agreement with
  `paperPiecewiseLineLength` away from the omitted cap and boundary rays.

### 3. Theorem 1 Integral Terms and Swapped Bounds (`main.tex:444–462`)
- **Compiled source (`Section 3.1`, `th:theo1`, `main.tex:457–461`)**:
  1. Term 1 integrates $\theta \in [0, \alpha_{\mathrm{n}}]$ and omits the symmetric branch
     $[\pi - \alpha_{\mathrm{n}}, \pi]$ present in Lemma 1 (`main.tex:397`).
  2. Terms 4 and 5 place $\theta$-dependent bounds $R(\cos\Omega \pm |\cot\theta|\sin\Omega)$ on
     the outer $\mathrm{d}r$ integral while $\theta$ is the inner integration variable, and Term 5
     writes $\int_{R(\cos\Omega - |\cot\theta|\sin\Omega)}^0$ for $r \ge 0$ on $[\pi, 2\pi]$.
  3. The integrands $p_1$–$p_5$ and limits apply to $u = r / \sin\theta$ rather than $r$.
- **Formalization witness & repair**: `Papers.arxiv_2412_00441.theo1_literal_omits_symm_branch`
  (witnessing strict positivity of $p_1$ and true chord length at $r = 1/2, R = 1, \Omega = \pi/6,
  \theta = 5\pi/6 \in (\pi - \alpha_{\mathrm{n}}, \pi)$) and
  `Papers.arxiv_2412_00441.theo1_literal_reversed_limits_discrepancy` (witnessing nontrivial
  $\theta$-dependence of the printed outer $\mathrm{d}r$ limits) in `PoissonLineSector.lean`.
  Integrating the exact `lineSegmentLengthInSector` directly via Fubini and Campbell–Mecke yields
  the exact headline identity `plp_palm_expected_sector_length` ($l_{\mathrm{P}}(R) =
  \lambda_{\mathrm{L}} \pi \Omega R^2 + R$).

### 4. Theorem 2 (`eq:len_blcp`, Eq. (5)), BLCP Cases 2, 5, 6, and Appendix A (`main.tex:418–436, 533–536, 878–913`)
- **Case 2 (`Section 3.2`, `eq:len_blcp`, `main.tex:422–423`)**: Prints
  $+ R^2 \arcsin(y_{\mathrm{A}}/R) + y_{\mathrm{A}}\sqrt{R^2 - y_{\mathrm{A}}^2}$ instead of
  $- R^2 \arcsin(y_{\mathrm{A}}/R) - y_{\mathrm{A}}\sqrt{R^2 - y_{\mathrm{A}}^2}$, prints
  $- m y_{\mathrm{A}}^2$ instead of $- m y_{\mathrm{B}}^2$, and exchanges the inner integral limits
  $\sqrt{R^2 - x^2}$ and $\sqrt{R_g^2 - x^2}$ (writing
  $\int_{\sqrt{R^2 - x^2}}^{\sqrt{R_g^2 - x^2} + r_0}$ instead of
  $\int_{\sqrt{R_g^2 - x^2}}^{\sqrt{R^2 - x^2} + r_0}$).
  - *Witnesses & repair*: `Papers.arxiv_2412_00441.blpCase2_literal_discrepancy` (strict
    inequality `blpSectorLengthIntegral < paperBlpSectorCase2` throughout the entire Case 2
    regime), `blpCase2_literal_discrepancy_witness` at $(n_{\mathrm{B}}, R_g, R, \Omega, r_0) =
    (1, 5, 4, \pi/4, 6/5)$, and repaired `blpSectorLengthIntegral_eq_case2_repaired`
    (`BinomialSectorCases.lean`).
- **Case 5 and unnumbered $y_{\mathrm{C}}$ display (`main.tex:428–429, 535`)**: The unnumbered
  display at `main.tex:535` writes `y_C` with an ambiguous $\pm$;
  Case 3 uses `+` (`blpIntersectYCPlus`), while Case 5 requires `-` (`blpIntersectYCMinus`) since
  choosing `+` puts $y_{C,+} > y_{\mathrm{B}}$. Moreover, `main.tex:428–429` prints
  $- \frac{2n_{\mathrm{B}}}{\pi R_g}\int_0^{y_{\mathrm{C}}}\int_{\sqrt{R_g^2-x^2}}^{mx+r_0}$
  (where $mx + r_0 \le -\sqrt{R_g^2 - x^2} < \sqrt{R_g^2 - x^2}$) instead of
  $+ \frac{2n_{\mathrm{B}}}{\pi R_g}\int_0^{y_{\mathrm{C}}}\int_{mx+r_0}^{-\sqrt{R_g^2-x^2}}$.
  - *Witnesses & repair*: `blpCase5_literal_yCPlus_outside_sector`,
    `blpCase5_literal_reversed_inner_bounds` at $(R_g, R, \Omega, r_0) = (2, 1, \pi/4, -5/2)$, and
    repaired `blpSectorLengthIntegral_eq_case5_repaired`.
- **Case 6 (`main.tex:430–432`) & Appendix A (`main.tex:910`)**:
  1. Case 6 requires the narrow-beam condition $R\sin\Omega \le R_g\cos\Omega$; when
     $R_g\cos\Omega < R\sin\Omega$, the sector ray $y = \cot\Omega \cdot x + r_0$ re-enters the
     generating disk $x^2 + y^2 < R_g^2$ on $[0, -y_{\mathrm{A}}]$
     (`blpCase6_wide_beam_reentry_witness` at $(10, 9, \pi/3, -11)$).
  2. Literal `main.tex:430–432` prints `+` on the inner-disk constant-density bracket (which is
     strictly negative because $y_{\mathrm{A}} < 0$), and subtracts
     $\int_{-y_{\mathrm{A}}}^{y_{\mathrm{B}}}\int_{-\sqrt{R^2 - x^2} + r_0}^{mx + r_0}$ instead
     of adding $\int_{-y_{\mathrm{A}}}^{y_{\mathrm{B}}}\int_{mx + r_0}^{\sqrt{R^2 - x^2} + r_0}$
     (`blpCase6_literal_discrepancy` at $(1, 2, 1, \pi/6, -29/10)$). Repaired in
     `blpSectorLengthIntegral_eq_case6_repaired` and unified across all six regimes in
     `blpSectorLengthIntegral_eq_closedForm`.
  3. Appendix A (`main.tex:910`) flips the inequality for Case 2 to the empty interval
     $(\sqrt{R_g^2 - (R\sin\Omega)^2} - R\cos\Omega, R_g - R]$ (printed accurately in
     `main.tex:424`) and labels the Case 6 condition `"case 5"` in prose. Separately, the remark
     after Lemma 2 (`main.tex:498`) prints $\mathcal{O}(r)$ for the decay of $\rho(r)$ as
     $r \to \infty$ rather than $\mathcal{O}(1/r)$.

### 5. Missing Parentheses in `eq:eq_md2` (`main.tex:560–561`)
- **Compiled source (`Section 4.1`, `main.tex:560–561`)**: Omits outer grouping parentheses around
  $\frac{p}{1 + \beta'_{\mathrm{SF}} \|\mathbf{w}_k\|^{-\alpha}} + (1 - p)$ inside the product
  $\prod_{\mathbf{w}_k \in \Phi_{k_0}}$. (Note also `main.tex:557` writes $\ge$ instead of $>$ for
  exponentially distributed $\sigma_{\mathbf{c}}$, leaving probabilities unchanged.)
- **Formalization witness & repair**: `Papers.arxiv_2412_00441.eq_md2_literal_parens_discrepancy`
  (`BinomialMomentsAndDetection.lean`) shows the strict gap at $m = 2$, while
  `condSuccessProbFinite` and `prob_signalFraction_gt_eq_condSuccessProbFinite`
  (`SignalFractionBasics.lean`) formalize the intended product formula.

### 6. Proof Displays and Corollary 1 (`main.tex:582, 605, 632–636`)
- **Proof displays (`Section 4.2`, `main.tex:582, 605`)**: Both Lemma 3 (`main.tex:582`) and
  Lemma 4 (`main.tex:605`) omit the outer exponent $b$ inside the expectation formula.
  - *Witnesses*: `plcp_proof_display_missing_b_discrepancy` and
    `blcp_proof_display_missing_b_discrepancy` (`BinomialMomentsAndDetection.lean`).
- **Corollary 1, `eq:cor_2` (`main.tex:632–636`)**: Setting $b = 1$ in Lemma 4 yields lower limit
  $0$ on the ego-street integral and outer exponent $n_{\mathrm{B}} - 1$ for the $n_{\mathrm{B}} - 1$
  independent BLP streets; literal `eq:cor_2` prints $\int_R^{R_{\mathrm{B}}}$ and exponent
  $n_{\mathrm{B}}$.
  - *Witnesses & repair*: `cor2_literal_discrepancy` ($n_{\mathrm{B}} = 1$) and
    `cor2_literal_exponent_discrepancy` ($n_{\mathrm{B}} = 2$), with repaired identity proven in
    `blcp_detectionSuccessProb_eq` (`BinomialMomentsAndDetection.lean`).

### 7. Chebyshev–Markov Reconstruction Formula and Left-Limit Notation (`main.tex:716, 723`)
- **Compiled source (`Section 4.3`, `main.tex:716, 723`)**:
  1. Line 716 omits the `1/2` factor from the midpoint average of the lower and upper Markov bounds,
     causing `paperCmReconstructedCDFLiteral` to exceed `1` (evaluating to `2` on $m_b = (1/2)^b$
     at $x_0 = 1$).
  2. Line 723 prints $F_{p_{\mathrm{SF}}}^*(x_0^{-1})$ (reciprocal) for the lower bound instead of
     the left-hand limit $F_{p_{\mathrm{SF}}}^*(x_0^-)$; at $x_0 = 1/2$, $x_0^{-1} = 2$ yields `1`
     instead of `0`.
- **Formalization witness & repair**: `Papers.arxiv_2412_00441.cm_reconstructed_half_erratum`
  (`MetaDistributionReconstruction.lean`). `cmReconstructedCDF` restores `1/2`, and
  `unitIntervalCdfLeft` formalizes the left-continuous evaluation matching `cmLowerBound`.

### 8. Minor Figure Label Notes (`Fig. 2`, `Fig. 3`, `Fig. 9`)
- **Figure 2 (`fig_4_2.pdf`, `Section 2.4`)**: Draws the ego radar coordinate as $(r, 0)$ instead
  of $(0, r)$ on the $y$-axis (`main.tex:302`).
- **Figure 3 (`test_2.pdf`, `Section 3.1`)**: Labels the sector full angle as $2\Omega_{\mathrm{B}}$
  rather than $2\Omega$ (`main.tex:372`).
- **Figure 9 (`blcp_lenoflines.pdf`, `Appendix A`)**: Labels the generating disk radius arrow as
  $R_{\mathrm{B}}$ rather than $R_g$.

### Scope & Parameterization Notes

- **Theorem 2 range hypothesis ($R \le R_g$)**: `blpSectorLengthIntegral_eq_closedForm` (and its
  casewise lemmas) assumes $0 < R \le R_g$, $0 < \Omega < \pi/2$, and the narrow-beam condition
  $R\sin\Omega \le R_g\cos\Omega$, matching the regime in which the radar sector radius does not
  exceed the BLP generating disk radius $R_g$.
- **Moment-domain restrictions in Lemmas 3–4 ($0 < p < 1$ for negative real parts)**: The paper
  states Lemmas 3–4 for arbitrary $b \in \mathbb{C}$. On the right half-plane $0 \le b.\mathrm{re}$,
  `plcp_moment_eq_of_re_nonneg` and `blcp_moment_eq_of_re_nonneg` hold for all $0 < p \le 1$ since
  conditional success factors remain bounded by $1$. For arbitrary $b \in \mathbb{C}$ (including
  non-real $b$ with $b.\mathrm{re} < 0$) and arbitrary real $b \in \mathbb{R}$, the formalization
  proves both the complex identities (`plcp_moment_eq`, `blcp_moment_eq`) and the real identities
  (`plcp_real_moment_eq`, `blcp_real_moment_eq`) under $0 < p < 1$ (together with integrability /
  bounded-support hypotheses), since negative moments can diverge when $p = 1$.
- **Abstract segment-bound parameterization `(a_P, b_P, a_B, b_B)` in Lemmas 3–4 and
  Corollary 1**: Rather than hard-coding the piecewise interfering-segment endpoints from `[18]`,
  Lemmas 3–4 and Corollary 1 parameterize `(a_P, b_P)` and `(a_B, b_B)` as abstract measurable
  functions `ℝ × ℝ → ℝ` with `a_P x ≤ b_P x` and `a_B x ≤ b_B x`, with bounded-support and
  bounded-length specializations (`plcp_moment_eq_of_bounded_support`,
  `plcp_real_moment_eq_of_bounded_support`, `blcp_moment_eq_of_bounded`,
  `blcp_real_moment_eq_of_bounded`) discharging the outer integrability assumptions.
