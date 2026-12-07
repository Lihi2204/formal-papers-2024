# Quantifying Jitter Transfer for Differential Measurement: Enhancing Security of Oscillator-Based TRNGs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results of **David Lubicz** and **Maciej Skorski**,
*Quantifying Jitter Transfer for Differential Measurement: Enhancing Security of Oscillator-Based
TRNGs* (compiled manuscript title: *Improved phase noise measurement for multi-ring oscillator
based TRNG*, `arXiv:2410.08259v1`).

## Formalization Notes

The notes below record two minor typographical and boundary discrepancies identified in the compiled
LaTeX source `main.tex` (`arXiv:2410.08259v1`), together with their
compiling Lean 4 counterexamples and amended statements in
`Papers/arxiv_2410_08259/VolatilityRecovery.lean`.

### 1. Section 3.1, Three-Oscillator System Display (`main.tex`, line 407, Eq. (17)): Second Row

- **Source location**: `main.tex`, Section 3.1, three-oscillator motivation display (compiled
  Eq. (17)), line 407 (`arXiv:2410.08259v1`).
- **Note**: In the three-oscillator motivation display (`main.tex`, lines 404–410), the second row
  (for the oscillator pair $(O_0, O_2)$) is printed as
  $${\sigma'}_{0,2}^2 = \left(\frac{f_1}{f_0}\right)^2 \sigma_2^2 + \sigma_2^2,$$
  whereas by Corollary 3 (`cor:transfer`, line 353:
  ${\sigma'}_{i,j}^2 = \frac{f_j^2}{f_i^2} \sigma_i^2 + \sigma_j^2$), the accumulated-volatility
  three-oscillator matrix in `eq:matrix_solve` (`main.tex`, lines 483–498, Eq. (19)), and the
  general system in `eq:volatilities_equations` (`main.tex`, lines 528 and 535, Eq. (20)), the
  transferred jitter variance for $(O_0, O_2)$ is
  $${\sigma'}_{0,2}^2 = \left(\frac{f_2}{f_0}\right)^2 \sigma_0^2 + \sigma_2^2.$$
- **Lean 4 counterexample and amended statement**:
  - `Papers.arxiv_2410_08259.eq17_second_row_discrepancy` evaluates both expressions on
    positive parameters $f_0 = 1, f_1 = 1, f_2 = 2$ and $\sigma_0 = \sigma_1 = \sigma_2 = 1$,
    showing $(f_1 / f_0)^2 \sigma_2^2 + \sigma_2^2 = 2 \ne 5 = (f_2 / f_0)^2 \sigma_0^2 + \sigma_2^2$.
  - `Papers.arxiv_2410_08259.accumulatedThreeROMatrix_mulVec_eq`,
    `Papers.arxiv_2410_08259.volatilitySystemMatrix_mulVec_one`, and
    `Papers.arxiv_2410_08259.volatilitySystemMatrix_mulVec_eq_iff` formalize and solve the
    consistent systems from `eq:matrix_solve` and `eq:volatilities_equations` with second row
    $(f_2 / f_0)^2 \sigma_0^2 + \sigma_2^2 = \hat{\sigma'}_{0,2}^2$.

### 2. Section 3.1, Corollary 4 & Appendix A.5 (`main.tex`, lines 618 and 863): Equal-Frequency Sharpness for $n \ge 3$ vs. $n = 2$

- **Source location**: `main.tex`, Section 3.1, unnumbered corollary
  following Theorem 3 (`thm:system_solution`), line 618, and Appendix A.5, line 863
  (`arXiv:2410.08259v1`).
- **Note**: Theorem 3 establishes the $\ell_\infty$ condition-number bound
  $$\kappa_\infty(M) \le \left(1 + L^2\right)\left(1 + \frac{3}{2} L^2\right), \quad L = \max_{i,j} \frac{f_i}{f_j},$$
  from $\|M\|_\infty \le 1 + L^2$ and $\|M^{-1}\|_\infty \le 1 + \frac{3}{2} L^2$. Corollary 4
  (line 618) and the proof in Appendix A.5 (line 863) state that at $L = 1$ (when all frequencies
  $f_0 = f_1 = \cdots = f_n > 0$ are equal), these inequalities become equalities so that the bound
  $\kappa_\infty(M) = (1 + 1^2)(1 + \frac{3}{2} \cdot 1^2) = 5$ is attained. In the explicit inverse
  $M^{-1}$ (`main.tex`, lines 571–606, Eq. (21)), the first three rows (indices $0, 1, 2$) have
  absolute row sum $\frac{1}{2} + \frac{1}{2} + \frac{1}{2} = \frac{3}{2}$ when all frequencies are
  equal, while each row $i \ge 3$ has absolute row sum $\frac{1}{2} + \frac{1}{2} + \frac{1}{2} + 1 = \frac{5}{2}$.
  Consequently, the upper bound $\kappa_\infty(M) \le (1 + L^2)(1 + \frac{3}{2} L^2)$ holds for all
  $n \ge 2$, and exact equality $\kappa_\infty(M) = 5$ at $L = 1$ holds for all $n \ge 3$ (four or
  more oscillators $O_0, \ldots, O_n$), whereas for $n = 2$ (the $3 \times 3$ system for
  $O_0, O_1, O_2$ with no rows $i \ge 3$) one has $\|M\|_\infty = 2$,
  $\|M^{-1}\|_\infty = \frac{3}{2} < \frac{5}{2}$, and $\kappa_\infty(M) = 3 < 5$.
- **Lean 4 counterexample and amended statement**:
  - `Papers.arxiv_2410_08259.linftyCondNumber_volatilitySystemMatrix_le` proves the upper bound
    $\kappa_\infty(M) \le (1 + L^2)(1 + \frac{3}{2} L^2)$ unconditionally for all $n = m + 2 \ge 2$
    (`Fin (m + 3)`).
  - `Papers.arxiv_2410_08259.linftyCondNumber_volatilitySystemMatrix_const_succ` proves exact
    attainment $\|M^{-1}\|_\infty = \frac{5}{2}$ and
    $\kappa_\infty(M) = 5 = (1 + 1^2)(1 + \frac{3}{2} \cdot 1^2)$ at equal frequencies $f_i = c > 0$
    for all $n = m + 3 \ge 3$ (`Fin (m + 4)`).
  - `Papers.arxiv_2410_08259.linftyCondNumber_volatilitySystemMatrix_const_three` and
    `Papers.arxiv_2410_08259.cor4_three_oscillators_not_sharp` prove that at $n = 2$
    (`Fin 3`) with equal frequencies $f_i = c > 0$, $\|M\|_\infty = 2$,
    $\|M^{-1}\|_\infty = \frac{3}{2}$, and $\kappa_\infty(M) = 3 \ne 5$.

## Source & Attribution

- **Title**: *Quantifying Jitter Transfer for Differential Measurement: Enhancing Security of Oscillator-Based TRNGs* (*Improved phase noise measurement for multi-ring oscillator based TRNG*)
- **Author(s)**: David Lubicz, Maciej Skorski
- **Copyright**: Copyright © 2024 David Lubicz, Maciej Skorski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.08259 (`arXiv:2410.08259v1`); arXiv cs.CR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, theorems, corollaries, remarks, and proofs from Sections 2–3 and
Appendix A of `arXiv:2410.08259v1` are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Probability Laws and Normal-Inverse Gaussian Mixtures (Section 2.1 & Appendix A.1)**:
   - Normal variance-mean mixtures `normalVarianceMeanMixture α β σ ν` built on
     `ProbabilityTheory.gaussianReal` and measure bind (`MeasureTheory.Measure.bind`), together with
     their independent random-variable representation $Y = \alpha + \beta V + \sigma \sqrt{V} N$,
     moment-generating function, cumulant-generating function, expectation, and law-of-total-variance
     formula.
   - The normal-inverse Gaussian distribution `nigMeasure α β μ δ` defined by its explicit density
     `nigPDFReal α β μ δ` in terms of Macdonald's modified Bessel function of the second kind
     `Real.besselK 1`, and its exact identification with the inverse Gaussian
     (`TauCeti.Probability.inverseGaussianMeasure`) normal variance-mean mixture via generalized
     inverse Gaussian kernel integration (`ProbabilityTheory.integral_gigKernel_Ioi`).

2. **Analytical Distributions of Rising Edges and Sampled Phases (Section 2.2 & Appendix A.1–A.2)**:
   - Continuous-time oscillator phase processes `oscillatorPhase` driven by filtered Brownian motion
     (`TauCeti.Probability.IsFilteredPreBrownianReal`), 1-periodic square-wave signals
     `oscillatorSignal`, rising-edge first-passage times `risingEdgeTime` / `risingEdgeTimeReal`
     (proved equal to `hittingAfter ... {k} 0` via `risingEdgeTime_eq_hittingAfter_singleton`),
     clock cycle durations `clockPeriodReal`, and sampled phases/bits (`eq:model`, `eq:bit_model`).
   - **Theorem 1 (`thm:main`)**:
     - Exact inverse Gaussian distribution
       $\mathsf{IG}\left(\frac{k - \phi_0}{f_0}, \frac{(k - \phi_0)^2}{\sigma_0^2}\right)$ of the
       $k$-th rising-edge hitting time $T_k$ (`hasLaw_risingEdgeTimeReal_inverseGaussianMeasure`).
     - Exact inverse Gaussian distribution $\mathsf{IG}\left(\frac{1}{f_0}, \frac{1}{\sigma_0^2}\right)$
       of the $k$-th clock period $T_{k+1} - T_k$ via the strong Markov property for shifted Brownian
       motion (`ClockPeriodStopping.lean`, `clockPeriodReal_eq_levelPassageTime_shiftedBrownian`,
       `hasLaw_clockPeriodReal_inverseGaussianMeasure`), and independence of consecutive clock cycles
       (`indep_clockPeriodReal_stoppedMeasurableSpace`, `indepFun_clockPeriodReal_risingEdgeTimeReal`,
       `iIndepFun_clockPeriodReal`).
     - Genuine two-oscillator $(W_0, W_1)$ distributions of the sampled phase $\Phi_1(T_k)$
       (`map_risingEdgeTimeReal_prod_sampledPhase`, `hasLaw_sampledPhase`), one-cycle phase increment
       $\Phi_1(T_{k+1}) - \Phi_1(T_k)$ (`hasLaw_sampledPhase_sub`, `hasLaw_sampledPhase_sub_nigMeasure`),
       and sampled bit $b_k = s_1(T_k)$ (`hasLaw_sampledBit`), matching `sampledPhaseLaw`,
       `phaseIncrementLaw`, and `nigMeasure`.
   - **Corollary 1 (`cor:mean_variance`)**: Exact closed-form mean and variance of the sampled phase
     $\Phi_1(T_k)$ (`integral_sampledPhase`, `variance_sampledPhase`, `integral_id_sampledPhaseLaw`,
     `variance_id_sampledPhaseLaw`).
   - **Corollary 2 (`cor:relating_jitters`)**: Exact identity
     $\frac{\mathbf{Var}[T]}{\mathbf{E}[T]^2} = \frac{\sigma^2}{f}$ relating cycle-duration variance
     and phase-noise volatility (`variance_div_sq_integral_inverseGaussian_clockPeriod`,
     `variance_div_sq_integral_clockPeriodReal`).

3. **Normal Approximation and Jitter Transfer Principle (Sections 2.3–2.4 & Appendix A.3–A.4)**:
   - **Theorem 2 (`thm:normal_approx`)**: Quantitative fourth-order cumulant-generating function
     expansion (`cgf_id_phaseIncrementLaw_expansion`), uniform remainder bound
     (`abs_cgf_standardizedPhaseIncrementLaw_sub_le`), uniform CGF/MGF and Lévy–Prokhorov
     convergence in $(f_1, \sigma_1) > 0$ (`tendstoUniformlyOn_cgf_standardizedPhaseIncrementLaw`,
     `tendsto_levyProkhorovDist_standardizedPhaseIncrementLaw_uniform`), and both sequential and
     uniform process-level convergence in distribution of the standardized sampled phase increment
     $\frac{\Phi_1(T_{k+1}) - \Phi_1(T_k) - \mu}{v}$ and standardized sampled phase $\Phi_1(T_k)$
     to $\mathsf{N}(0, 1)$ (`tendstoInDistribution_standardized_sampledPhase_sub`,
     `tendsto_levyProkhorovDist_standardized_sampledPhase_sub_uniform`,
     `tendstoInDistribution_standardized_sampledPhase`).
   - **Corollary 3 (`cor:transfer`, Jitter Transfer Principle)**: Exact mean and variance
     equivalence at every rising edge $t_k = \frac{k - \phi_0}{f_0}$
     (`integral_sampledPhase_eq_transferred`, `variance_sampledPhase_eq_transferred`), matching-parameter
     and uniform standardized Lévy–Prokhorov equivalence
     (`tendsto_standardizedPhaseIncrementLaw_transferredIncrementLaw`,
     `tendsto_levyProkhorovDist_standardized_eq_transferred_uniform`), exact jitter-free clock
     (`σ₀ = 0`) characterizations (`risingEdgeTimeReal_jitterFree`, `hasLaw_sampledPhase_jitterFree`,
     `hasLaw_sampledBit_jitterFree`), and fixed-parameter small-jitter ($\sigma_0 \to 0$) convergence
     of both phase and sampled-bit distributions (`tendsto_sampledPhaseLaw_map_squareWave_and_transferred`,
     `tendsto_sampledBit_transferredBit`).
   - **Remarks 2 and 3**: Period-jitter transfer
     $\sigma' = \sqrt{\frac{f_0}{f_1} \sigma_0^2 + \sigma_1^2}$ (`transferredVolatility_periodJitter`,
     `transferredVolatility_periodJitter_of_clockPeriodReal`) and time-jitter transfer
     $\sigma' = \sqrt{\sigma_0^2 + \sigma_1^2}$ (`transferredVolatility_timeJitter`).

4. **Individual Oscillator Volatility Recovery from Differential Measurements (Section 3 & Appendix A.5)**:
   - Method 1 homogeneous-technology volatility recovery (`pairwiseTransferredVar_eq_of_homogeneous`,
     `recoverVolatilitySq_method1`) and the three-oscillator accumulated-volatility linear system
     (`accumulatedThreeROMatrix`, `det_accumulatedThreeROMatrix`,
     `accumulatedThreeROMatrix_mulVec_eq_iff`).
   - **Theorem 3 (`thm:system_solution`)**: Explicit block inverse `volatilitySystemInvMatrix` of
     the $(n + 1) \times (n + 1)$ differential-measurement system matrix `volatilitySystemMatrix`,
     unique closed-form solution (`volatilitySystemMatrix_mulVec_eq_iff`), $\ell_\infty$ operator
     norm bounds $\|M\|_\infty \le 1 + L^2$ and $\|M^{-1}\|_\infty \le 1 + \frac{3}{2} L^2$,
     condition-number bound $\kappa_\infty(M) \le (1 + L^2)\left(1 + \frac{3}{2} L^2\right)$
     (`linftyCondNumber_volatilitySystemMatrix_le`), worst-case $\ell_\infty$ relative error
     bound (`relError_volatilitySystemMatrix_le`), and the general $(n + 1)$-oscillator
     accumulated-volatility formulation (`accumulatedVolatilitySystemMatrix`,
     `linftyCondNumber_accumulatedVolatilitySystemMatrix_le`,
     `relError_accumulatedVolatilitySystemMatrix_le`).
   - **Corollary 4**: Stability under bounded frequency ratios
     (`linftyCondNumber_volatilitySystemMatrix_le_of_div_le`) and exact attainment
     $\kappa_\infty(M) = 5 = (1 + L^2)\left(1 + \frac{3}{2} L^2\right)$ at equal frequencies
     ($L = 1$) for $n \ge 3$ (`linftyCondNumber_volatilitySystemMatrix_const_succ`).

The Monte Carlo bit-generation simulation procedure (Section 3.1 Algorithm 1, `algo:simul`,
`main.tex:418–451`) and the empirical simulation and Cyclone V FPGA measurement tables
(Section 3.1 Tables 1–2 and Section 4 Tables 3–5) are numerical/experimental artifacts and are not
part of the deductive theorems.

## Section-to-Module Mapping

| Source Section (`arXiv:2410.08259v1`) | Lean 4 Module |
|:--- |:--- |
| Section 2.1 (Probability laws) & Appendix A.1 (MGF/NIG identities) | `Papers/arxiv_2410_08259/MixtureAndNIG.lean` |
| Inverse Gaussian hitting law & strong Markov post-stopping Brownian increments | `Papers/arxiv_2410_08259/ClockPeriodStopping.lean` |
| Section 2.1 (Oscillator model) & Section 2.2 (Theorem 1, Corollaries 1–2, Appendix A.1–A.2) | `Papers/arxiv_2410_08259/RisingEdgesAndPhases.lean` |
| Section 2.2 (Two-oscillator `Φ₁(T_k)`, `Φ₁(T_{k+1}) - Φ₁(T_k)`, `b_k`, cycle independence) | `Papers/arxiv_2410_08259/SampledPhaseLaws.lean` |
| Section 2.3 (Theorem 2, Appendix A.4) & Section 2.4 (Corollary 3, Remarks 2–3, Appendix A.3) | `Papers/arxiv_2410_08259/NormalApproxAndTransfer.lean` |
| Sections 2.3–2.4 (Two-oscillator CLT, bit/phase transfer, period-jitter variance bridge) | `Papers/arxiv_2410_08259/JitterTransfer.lean` |
| Section 3.1 (Method 1, 3-RO & general `(n + 1)`-RO systems, Theorem 3, Corollary 4) & Appendix A.5 | `Papers/arxiv_2410_08259/VolatilityRecovery.lean` |
| Root export module | `Papers/arxiv_2410_08259.lean` |
