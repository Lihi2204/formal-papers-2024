# Stationary Phase Analysis of Ambient Noise Cross-Correlations: Focusing on Non-Ballistic Arrivals

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yunyue Elita Li, Feng Zhu, and Jizhong Yang, *"Stationary phase analysis of ambient noise cross-correlations: Focusing on non-ballistic arrivals"* (`arXiv:2403.07167v1`, *JGR: Solid Earth* manuscript).

## Formalization Notes

The notes below record four typographical or formula discrepancies between the compiled source text (`agujournaltemplate.tex`, `arXiv:2403.07167v1`) and the mathematical derivations/figures in the paper, together with the amended theorems and counterexamples formalized in Lean 4.

### 1. Stationary Phase Derivative Equation for a Single Point Scatterer

- **Source location**: `agujournaltemplate.tex`, line 270.
- **Note**: Differentiating
  $$\phi_{cc}^{u_1, u_2}(\theta) = \frac{(x_s - x_1)\sin\theta}{v} - \frac{y_s\cos\theta}{v} + \frac{d_{s,R_2}}{v}$$
  (`agujournaltemplate.tex`, line 266) with respect to $\theta$ yields
  $$\frac{\partial \phi_{cc}^{u_1,u_2}}{\partial \theta} = \frac{(x_s - x_1)\cos\theta + y_s\sin\theta}{v}.$$
  Line 270 prints $(x_s - x_1)\sin\theta + y_s\sin\theta = 0$ (repeating $\sin\theta$ in the first term) before immediately deducing the true tangent relation $\tan\theta = -(x_s - x_1)/y_s$ on line 271.
- **Formalization**: `Papers.arxiv_2403_07167.pointScatterPhase_deriv_eq_zero_iff` and `pointScatterPhase_deriv_eq_zero_iff_tan` (`Papers/arxiv_2403_07167/PointScatter.lean`) prove the amended condition $(x_s - x_1)\cos\theta + y_s\sin\theta = 0$, while `pointScatterPhase_lit_typo_counterexample` constructs an explicit counterexample at $x_1 = 0$, $x_s = 1$, $y_s = 1$, $v = 1$, $\theta = -\pi/4$ where $\partial_\theta \phi_{cc}^{u_1,u_2}(\theta) = 0$ holds whereas $(x_s - x_1)\sin\theta + y_s\sin\theta = -\sqrt{2} \neq 0$.

### 2. Planar Reflector Slope Sign (`agujournaltemplate.tex`, line 326 vs. Figure `fig:PlaneS`)

- **Source location**: `agujournaltemplate.tex`, line 326 and Figure `fig:PlaneS` (`PlaneScatter.pdf`).
- **Note**: Line 326 writes the planar reflector as $y = \tan(\alpha) x + b$, which slopes upward to the right for $\alpha \in (0, \pi/2)$. In Figure `fig:PlaneS`, however, the angle $\alpha$ is measured clockwise below the horizontal so the reflector dips downward to the right ($x\sin\alpha + y\cos\alpha + H = 0$, i.e., $y = -\tan(\alpha)x - H/\cos\alpha$). Only this downward-dipping orientation matches Snell's law $\beta = \theta + \alpha$ (`\label{inciangle}`, line 328) and the reflected angle $\theta' = \pi - (\theta + 2\alpha)$ (`\label{refangle}`, line 336).
- **Formalization**: `Papers.arxiv_2403_07167.onReflector` and `onReflector_iff_eq_y` (`Papers/arxiv_2403_07167/PlanarInterface.lean`) formalize the downward-dipping reflector $x\sin\alpha + y\cos\alpha + H = 0$ matching Figure `fig:PlaneS`, and `\label{refangle}`.

### 3. Law-of-Sines Denominators for the Planar Reflector

- **Source location**: `agujournaltemplate.tex`, lines 340–341.
- **Note**: In the two triangles between the reflector normal through $P = (x_h, y_h)$ and the perpendiculars of lengths $h_1, h_2$ from $R_1 = (x_1, 0)$ and $R_2 = (x_2, 0)$ to the reflector, the horizontal segments $x_h - x_1$ and $x_2 - x_h$ lie opposite the incidence/reflection angle $\beta = \theta + \alpha$, while the ray segments $h_1/\cos\beta$ and $h_2/\cos\beta$ lie opposite the angles $\pi/2 - \alpha$ and $\pi/2 + \alpha$ formed by the reflector normal with the $x$-axis. Lines 340–341 print $\sin(\pi/2 - \theta)$ and $\sin(\theta' - \pi/2)$ in the right-hand denominators instead of $\sin(\pi/2 - \alpha)$ and $\sin(\pi/2 + \alpha)$.
- **Formalization**: `Papers.arxiv_2403_07167.angleSystem_lawOfSines_iff_unique` (`Papers/arxiv_2403_07167/PlanarInterface.lean`) proves equivalence and unique solvability for $(x_h, \theta)$ of the repaired Law-of-Sines system, and `angleSystem_lit_typo_counterexample` exhibits a horizontal reflector ($\alpha = 0$, $x_1 = 0$, $x_2 = 2$, $h_1 = h_2 = 1$, $\theta = \pi/4$, $\beta = \pi/4$, $\theta' = 3\pi/4$) where the true system holds with common value $\sqrt{2}$ whereas the printed right-hand expressions evaluate to $2 \neq \sqrt{2}$.

### 4. Receiver Label for the Negative-Lag Planar Reflection Branch (`agujournaltemplate.tex`, line 365)

- **Source location**: `agujournaltemplate.tex`, line 365.
- **Note**: For the reverse specular reflection branch ($R_2 \to P \to R_1$, illustrated in Figure `fig:Pl_SPZ`), line 365 writes that the primary wave passes through $R_2$, reflects off the plane, and is *"recorded by $R_2$"*, whereas it is recorded by $R_1$ to form the cross-correlation between $R_1$ and $R_2$.
- **Formalization**: `Papers.arxiv_2403_07167.planarReversePhase` and `planarReversePhase_at_stationary` (`Papers/arxiv_2403_07167/PlanarInterface.lean`) formalize the reverse branch from $R_2$ via $P$ to $R_1$ and its stationary negative lag.

## Source & Attribution

- **Title**: *Stationary phase analysis of ambient noise cross-correlations: Focusing on non-ballistic arrivals*
- **Author(s)**: Yunyue Elita Li, Feng Zhu, Jizhong Yang
- **Copyright**: Copyright © 2024 Yunyue Elita Li, Feng Zhu, Jizhong Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.07167 (`arXiv:2403.07167v1`); arXiv physics.geo-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems, lemmas, definitions, and counterexamples in this formalization are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero `sorry`s.

- **Complete coverage**: All analytical derivations, stationary phase conditions, closed-form arrival lags, multiple-scattering series bounds, geometric reflector/scatterer constructions, Table 1 arrival classifications and amplitudes, SNR stacking thresholds, and source–medium ambiguity/velocity-shift theorems across Sections 2.1, 2.2, 2.3.1, 2.3.2, 2.3.3, and 3 of `agujournaltemplate.tex` (`arXiv:2403.07167v1`) are formalized with complete proofs. Four typographical/formula discrepancies in the preprint are documented in `## Formalization Notes` with explicit compiling counterexamples and amended theorems. Synthetic wavefield plots (`fig:Pt_XC`, `fig:Pl_XC`, `fig:stackpower`, `fig:GFneqXCF`, `fig:srcshift`) illustrate the analytical formulas whose mathematical laws—including the $1/\sqrt{N_{\mathrm{stk}}}$ stack-power scaling for $N_{\mathrm{stk}} \in \{2812, 11250, 45000, 180000\}$ and the apparent time shift $\Delta\tau = \Delta t_c$ at constant medium velocity $\Delta v = 0$—are proved directly.
- **Canonical carriers**: 2D receiver, scatterer, and planar-reflector geometry is modeled in `EuclideanSpace ℝ (Fin 2)` using `inner`, `dist`, and `norm`; frequency-domain wavefields, cross-correlations, stationary phase conditions, and multiple-scattering series use `Complex`, `Real`, `HasDerivAt`, `deriv`, `Real.sin`, `Real.cos`, `Real.arctan`, `Complex.exp`, `Finset.sum`, and `tsum`.

## Paper-to-Module Mapping

| Source Location | Mathematical Content | Lean Module & Declarations |
|:--- |:--- |:--- |
| Section 2.1 (`agujournaltemplate.tex:68–138`, `\label{noisefield}`–`\label{cc_same_src_st}`, `fig:geometry`) | Plane-wave noise superposition, two-receiver cross-correlation phase `\phi_{cc}`, Scenario #1 (vanishing expectation for uncorrelated distinct sources and `1/\sqrt{N_{\mathrm{stk}}}` finite-stack RMS decay), and Scenario #2 (stationary angles `\theta = \pm\pi/2` giving ballistic arrivals `\pm(x_2 - x_1)/v`) | `Papers.arxiv_2403_07167.UncorrelatedNoise` (`planeWaveTravelTime`, `noiseFieldSum`, `crossCorr`, `crossCorrPhase`, `ensembleAvg_crossCorr_noiseFieldSum`, `crossTalk_stack_rms_bound`, `sameSourcePhase`, `sameSourcePhase_stationary_iff_on_Icc`, `stationarySameSourceCrossCorr_pair`) |
| Section 2.2 (`agujournaltemplate.tex:141–225`, `\label{cccond1}`–`\label{res-freq}`, `fig:cc-corr-src`) | Time- or angle-correlated sources: MVT characterization `T(t) = t + t_c`, collinear angle stationarity `\theta = \pm\pi/2`, `\theta' = \pm\theta`, four asymmetric stationary phases `\phi^{cs}_{cc}`, single scattering `t_c = d/v`, multiple-scattering series with `O(\|\alpha_1\alpha_2\|^3)` remainder, and resonance frequency `f_c = v/(2d)` | `Papers.arxiv_2403_07167.CorrelatedSources` (`correlatedPhase`, `time_correlation_linear_iff`, `correlated_angle_stationary_iff`, `CorrelatedAngleBranch`, `correlatedStationaryPhase`, `singleScatterLag`, `singleScatterCrossCorr`, `multiScatterLag`, `multiScatterExactSeries`, `multiScatterSimpSeries`, `multiScatter_series_diff_norm_le`, `resonanceFreq`) |
| Section 2.3.1 (`agujournaltemplate.tex:231–320`, `\label{prim-src}`–`\label{Single-GF-XT}`, `fig:Point`, `fig:Pt_SPZ`) | Single point scatterer `(x_s, y_s)` in a 2D homogeneous medium: stationary angle `\theta = \psi + \pi/2` yielding causal and acausal scattered arrivals `\pm(d_{s,R_1} + d_{s,R_2})/v`, all-angle stationary precursory cross-talk `(d_{s,R_2} - d_{s,R_1})/v`, and counterexample/repair for `\label{stn-phi-PS}` | `Papers.arxiv_2403_07167.PointScatter` (`planarPoint`, `planarDist`, `primPlaneWave`, `sctCircularWave`, `pointScatterPhase`, `pointScatterPhase_deriv_eq_zero_iff`, `pointScatterPhase_lit_typo_counterexample`, `pointScatterPhase_stationary_at_angle`, `pointScatterPhase_reverse_eq`, `scatterCrossTalkPhase`, `abs_scatterCrossTalkPhase_lt_ballistic`, `ballistic_lt_pointScatterPhase_stationary`) |
| Section 2.3.2 (`agujournaltemplate.tex:322–388`, `\label{inciangle}`–`\label{Single-PlaneS}`, `fig:PlaneS`, `fig:Pl_SPZ`) | Planar reflector in a 2D homogeneous medium: Snell's law `\beta = \theta + \alpha` and `\theta' = \pi - (\theta + 2\alpha)`, mirror-image receivers `R'_1, R'_2`, existence and uniqueness of the stationary angle, post-ballistic arrival bound, absence of precursory cross-talk, and repaired Law-of-Sines system | `Papers.arxiv_2403_07167.PlanarInterface` (`onReflector`, `receiverHeight`, `sameSide_iff_no_segment_intercept`, `mirrorReceiver1`, `specularPoint`, `incidentAngle`, `reflectedWaveAngle`, `waveDir_reflected_eq_reflect`, `planarPhase`, `existsUnique_stationaryAngle`, `planarPhase_at_stationary_eq`, `ballistic_lt_planarStationaryLag`, `planarReflSelfCorr_stationary_iff`, `angleSystem_lawOfSines_iff_unique`, `angleSystem_lit_typo_counterexample`) |
| Section 2.3.3 & Section 3 (`agujournaltemplate.tex:389–485`, `fig:stackpower`, `fig:GFneqXCF`, `fig:srcshift`) | Table 1 arrival classification and amplitudes, SNR threshold `N^{\mathrm{spz}}\alpha > N_{\mathrm{ol}}/\sqrt{N_{\mathrm{stk}}}`, random-media point-scatterer superposition, source-vs-medium non-uniqueness, apparent velocity-shift effect `\Delta\tau = \Delta t_c` at `\Delta v = 0`, and velocity-ratio recovery `\tau_1/\tau_2 = v_2/v_1` when `t_c = 0` | `Papers.arxiv_2403_07167.AmbiguityAndSNR` (`MathOrigin`, `ArrivalOrigin`, `ArrivalTiming`, `tableAmplitude`, `table1_classification`, `scattering_exceeds_crosstalk_iff`, `minStack_for_snr`, `stackPower_numeric_scaling`, `randomMedia_pointScatter_ensemble_crosstalk`, `source_medium_ambiguity`, `apparent_shift_from_source_time_shift`, `velocity_ratio_from_scattered_lag_when_uncorrelated`, `scattering_velocity_ratio_recovery`) |
