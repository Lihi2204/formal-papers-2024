# On the Efficiency of an Autonomous Dynamic Szilard Engine Operating on a Single Active Particle

Lean 4 formalization of Luca Cocconi and Letian Chen, *On the efficiency of an autonomous dynamic Szilard engine operating on a single active particle* (`arXiv:2401.08496v1`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

## Formalization Notes

The following discrepancies were identified while formalizing Luca Cocconi and Letian Chen, *On the efficiency of an autonomous dynamic Szilard engine operating on a single active particle* (`arXiv:2401.08496v1`). Each item is accompanied by a compiling counterexample on canonical carriers in the Lean 4 formalization.

1. **Equation (2) (, `main.tex` lines 113–115) — sign placement in the $w = -1$ transition-rate block**:
   In Eq. (2), the column-convention conditional transition-rate matrix $\Xi_s(t)$ acting on $\mathbf{P}_s(t) = (P_{s=+1}(t), P_{s=-1}(t))^{\mathsf{T}}$ is printed for $w(t) = -1$ as
   $$m \begin{pmatrix} 1 - \epsilon & \epsilon \\ -(1 - \epsilon) & -\epsilon \end{pmatrix},$$
   which places the minus sign on the off-diagonal $(2, 1)$ entry instead of the diagonal $(1, 1)$ entry (rendering the $(1, 1)$ exit-rate diagonal entry strictly positive and breaking zero column sums whenever $m > 0$ and $\epsilon < 1$). The physically consistent column-convention block is
   $$m \begin{pmatrix} -(1 - \epsilon) & \epsilon \\ 1 - \epsilon & -\epsilon \end{pmatrix}$$
   (`directAuxColMatrix m ε false`), whose transpose matches the fixed-$w$ block of the joint four-state Markov generator `directGenerator` up to the $-\alpha I$ tumbling exit rate.
   - **Lean witness**: `Papers.arxiv_2401_08496.erratum_eq2_literal_diag_pos` in [`DirectMeasurement.lean`](Papers/arxiv_2401_08496/DirectMeasurement.lean).

2. **Equations (7), (9), and critical error $\epsilon_c$ (, , `main.tex` lines 178, 185, 197–198) — overall factor of $2$ and $4\epsilon$ coefficient**:
   With maximum full-observability power $\dot{W}_{\max} = \nu^2 / 4$, naïve direct protocol $F_{\rm ext}^{(n)}(s) = -s\nu / 2$, and steady-state correlations $\langle w s \rangle = m(1 - 2\epsilon)/(2\alpha + m)$ and $\langle s^2 \rangle = 1$, evaluating $\langle \dot{W}[F_{\rm ext}^{(n)}] \rangle = -\langle F_{\rm ext}^{(n)}(s)(\nu w + F_{\rm ext}^{(n)}(s)) \rangle$ gives
   $$\langle \dot{W}[F_{\rm ext}^{(n)}] \rangle = \frac{\nu^2}{2}\left[\langle w s \rangle - \frac{1}{2}\langle s^2 \rangle\right] = \dot{W}_{\max}\frac{m(1 - 4\epsilon) - 2\alpha}{2\alpha + m},$$
   with critical error threshold $\epsilon_c = (m - 2\alpha)/(4m)$ above which extracted power becomes negative, and informational efficiency
   $$\eta^{(n)} = \beta \dot{W}_{\max} \frac{m(1 - 4\epsilon) - 2\alpha}{\alpha m (1 - 2\epsilon)\ln[(1 - \epsilon)/\epsilon]} = \frac{\beta \dot{W}_{\max}}{\ln[(1 - \epsilon)/\epsilon]}\left[\frac{1 - 4\epsilon}{\alpha(1 - 2\epsilon)} - \frac{2}{m(1 - 2\epsilon)}\right].$$
   In `arXiv:2401.08496v1`, Eq. (7) omits an overall factor of $2$ in the prefactor ($\frac{\nu^2}{4}$ instead of $\frac{\nu^2}{2}$), giving $\dot{W}_{\max}\frac{m(\frac{1}{2} - \epsilon) - \alpha}{2\alpha + m}$, which also doubles the critical threshold to $\epsilon_c = (m - 2\alpha)/(2m)$ (line 185) and propagates into Eq. (9). At $\alpha = 1/100$, $m = 1$, $\epsilon = 2/5$, $\nu = 2$, the actual naïve power is strictly negative, whereas the printed Eq. (7) expression exceeds the optimal Bayesian power.
   - **Lean witness & amended theorems**: `Papers.arxiv_2401_08496.erratum_eq7_naive_power_gt_bayesian`, `directNaivePower_eq`, `directNaiveCritError`, `directNaiveEfficiency_eq`, and `directNaiveEfficiency_eq_sub` in [`DirectMeasurement.lean`](Papers/arxiv_2401_08496/DirectMeasurement.lean).

3. **Equations (12)–(13) (, `main.tex` lines 230, 236) — denominator $2\alpha + m$ misprinted as $m + 4\alpha$**:
   Dividing the Bayesian extracted power $\langle \dot{W}[F_{\rm ext}^{(b)}] \rangle = \dot{W}_{\max} m^2 (1 - 2\epsilon)^2 / (2\alpha + m)^2$ (Eq. (11)) by $\beta^{-1}\dot{\mathcal{S}}_{\rm exc}$ with $\dot{\mathcal{S}}_{\rm exc} = \alpha m (1 - 2\epsilon)\ln[(1 - \epsilon)/\epsilon]/(2\alpha + m)$ (Eq. (5)) yields
   $$\eta^{(b)} = \frac{\beta \dot{W}_{\max} m (1 - 2\epsilon)}{\alpha(2\alpha + m)\ln[(1 - \epsilon)/\epsilon]}, \qquad \lim_{\epsilon \to (1/2)^-} \eta^{(b)} = \frac{\beta \dot{W}_{\max} m}{2\alpha(2\alpha + m)}.$$
   In `arXiv:2401.08496v1` Eqs. (12)–(13), the factor $(2\alpha + m)$ in the denominator is written as $(m + 4\alpha)$.
   - **Lean witness & amended theorems**: `Papers.arxiv_2401_08496.erratum_eq12_denominator_ne`, `directBayesianEfficiency_eq`, and `tendsto_directBayesianEfficiency_nhdsLT_half` in [`DirectMeasurement.lean`](Papers/arxiv_2401_08496/DirectMeasurement.lean).

4. **Section III.B (`main.tex` line 404 & Fig. 4 caption, line 415) — sign of $\eta_{\rm lin}^{(n)}$ for $D_Q / \alpha > 1$**:
   In `arXiv:2401.08496v1` line 404 and the caption of Fig. 4, the closed-form dimensionless linearised naïve efficiency $\eta_{\rm lin}^{(n)}$ (Eq. (26)) under the Stokes–Einstein relation $D_x = \beta^{-1}$ is reported to achieve a positive global maximum $\simeq 0.0794$ at $\mathrm{Pe} = 2.159\dots$ and $D_Q / \alpha = 2.797\dots$. Because $\frac{\mathrm{Pe}}{8}(1 - \frac{\mathrm{Pe}}{4}) \le \frac{1}{8}$ for all $\mathrm{Pe} \in \mathbb{R}$, the numerator $\frac{\mathrm{Pe}}{8}(1 - \frac{\mathrm{Pe}}{4}) - \frac{D_Q}{8\alpha}$ is strictly negative for all $D_Q / \alpha > 1$ (positive efficiency requires $D_Q / \alpha < \mathrm{Pe}(1 - \mathrm{Pe}/4) \le 1$, and the maximum $\simeq 0.0794$ occurs at $\mathrm{Pe} \approx 2.159$ and $\alpha / D_Q \approx 2.797$, i.e., $D_Q / \alpha \approx 0.3575$).
   - **Lean witness**: `Papers.arxiv_2401_08496.erratum_lin_naive_efficiency_neg` in [`IndirectMeasurement.lean`](Papers/arxiv_2401_08496/IndirectMeasurement.lean).

## Source & Attribution

- **Title**: *On the efficiency of an autonomous dynamic Szilard engine operating on a single active particle*
- **Author(s)**: Luca Cocconi, Letian Chen
- **Copyright**: Copyright © 2024 Luca Cocconi, Letian Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.08496 (`arXiv:2401.08496v1`); arXiv cond-mat.stat-mech (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All analytical definitions, steady-state distributions, entropy production rates, power and informational efficiency formulas, optimality and dominance inequalities, decoupling and high-activity limits, and Appendix A harmonic-trap conditional densities and moments in `arXiv:2401.08496v1` are formalized under standard Lean axioms:

- **Direct measurement (Section II, Eqs. (1)–(13))**:
  - Four-state continuous-time Markov generator `directGenerator` on `(w, s) ∈ Bool × Bool`, proof of Markov generator and irreducibility properties (`directGenerator_isMarkovGenerator`, `directGenerator_isIrreducibleGenerator`), steady-state distribution `directStationary` (`directGenerator_vecMul_stationary_eq_zero`), and invariance under the matrix exponential semigroup (`directGenerator_stationary_exp_invariant`).
  - Schnakenberg four-state Markov entropy production rate (`directMarkovEPR_eq`) and equivalence with the Onsager–Machlup excess entropy production rate under the dual-reversed protocol convention `F†(s) = -F(s)` (`directExcessEPR_eq_directMarkovEPR`).
  - Naïve direct protocol (`directNaivePower_eq`, critical error threshold `directNaiveCritError`, `directNaiveEfficiency_eq`, `directNaiveEfficiency_eq_sub`), conversion relation to total-dissipation efficiency (`directNaive_malgaretti_pagonabarraga`), and unbounded efficiency growth as `ν → ∞` (`tendsto_directNaiveEfficiency_atTop`).
  - Bayesian direct protocol (`directBayesianForce_eq`), global power optimality among all `s`-dependent protocols (`directAvgPower_le_directBayesianPower`), strict dominance over the naïve protocol (`directNaivePower_lt_directBayesianPower`), informational efficiency (`directBayesianEfficiency_eq`), decoupling limit as `ε → (1/2)⁻` (`tendsto_directBayesianEfficiency_nhdsLT_half`), and divergence as `ν → ∞` (`tendsto_directBayesianEfficiency_atTop`).
- **Harmonic-trap steady-state statistics (Appendix A, Eqs. (26)–(30))**:
  - Evaluation of the Pfaff-continued Gauss hypergeometric function `₂F₁(1, 1/2; 3/2; -1) = π / 4` via the alternating Leibniz series (`leibniz_pi_over_four`, `ordinaryHypergeometricPfaff_one_half_neg_one`).
  - Tucci et al. stationary conditional probability density `tucciCondDensity`, Euler-Beta normalization constant `tucciNormConst`, normalization to `1 / 2` (`integral_tucciCondDensity`), Fubini interchange (`fubini_gaussian_beta_moment`), and Beta-weight moments (`integral_z_mul_tucciBetaWeight`, `integral_z_sq_mul_tucciBetaWeight`).
  - Specialization to the auxiliary measurement variable `Q` (`auxQCondDensity_eq`, `integral_auxQCondDensity`, `integral_auxQMarginalDensity`), exact steady-state moments `⟨w Q⟩ = Pe / 4` (`auxQ_corr_eq`) and `⟨Q^2⟩ = D_Q / (2 α) + (Pe / 2)(1 + Pe / 4)` (`auxQ_second_moment_eq`), and Ornstein–Uhlenbeck Gaussian convolution identities (`auxQCondDensity_eq_conv_gaussian`, `auxQMarginalDensity_eq_conv_gaussian`).
- **Indirect measurement (Section III, Eqs. (14)–(32))**:
  - Trajectory log-odds confidence parameter `indirectConfidenceParam`, posterior motility probabilities `indirectPosteriorProb`, bijection (`indirectConfidenceParam_indirectPosteriorProb`), and cubic Taylor bound for the optimal feedback force (`abs_indirectOptimalForce_sub_linearized_le`).
  - Joint `(x, Q)` diffusion covariance matrix `indirectDiffCov` and inverse `indirectDiffCovInv` (`indirectDiffCov_mul_inv`), Stratonovich Onsager–Machlup action difference under the dual-reversed convention (`indirectOMActionDiff_dualReversed`), closed-form excess entropy production rate `indirectExcessEPR` derived from the steady-state moments (`indirectExcessEPR_from_moments`), divergence as `D_Q → 0⁺` (`tendsto_indirectExcessEPR_nhdsGT_zero`), and non-vanishing limit `2 α` as `D_Q → ∞` (`tendsto_indirectExcessEPR_atTop`).
  - Full nonlinear naïve indirect protocol (`indirectNaivePower`, strict bound `indirectNaivePower_lt_maxExtractablePower`), closed-form linearised naïve power and efficiency (`indirectLinearizedPower_eq`, `indirectLinearizedEfficiency_eq`, `indirectLinearizedEfficiency_stokesEinstein`), critical noise threshold (`indirectLinearizedPower_pos_iff`), unboundedness of the nonlinear efficiency at large `Pe` (`tendsto_indirectNaiveEfficiency_unbounded`), and Gaussian-convolved Bayesian indirect protocol (`indirectBayesianCondProb_sum`, `indirectBayesianForce_eq_posterior_diff`, `abs_indirectBayesianForce_le`).

**Scope note on non-closed-form numerical integrals**: As noted explicitly in Section III.B–C of `arXiv:2401.08496v1` (lines 409, 419, 446, and 472), no closed-form expressions exist for the average power and efficiency of the nonlinear `tanh` protocol (`indirectNaivePower`) or the Gaussian-convolved Bayesian protocol (`indirectBayesianForce`), which the preprint evaluates via numerical quadrature to generate Figs. 2–4; accordingly, the formalization proves their exact integral definitions, posterior normalization, uniform force bounds, strict power upper bounds, and asymptotic efficiency scaling.

Four algebraic/typographical discrepancies identified in `arXiv:2401.08496v1` are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2401_08496.lean`](Papers/arxiv_2401_08496/): Root module re-exporting all formalization modules.
- [`Papers/arxiv_2401_08496/DirectMeasurement.lean`](Papers/arxiv_2401_08496/DirectMeasurement.lean): Section II (direct coupling to `w`, four-state generator, excess EPR, naïve and Bayesian protocols, and formalization notes witnesses for Eqs. (2), (7), (9), (12), and (13)).
- [`Papers/arxiv_2401_08496/HarmonicTrapMoments.lean`](Papers/arxiv_2401_08496/HarmonicTrapMoments.lean): Appendix A (hypergeometric evaluation `₂F₁(1, 1/2; 3/2; -1) = π / 4`, Tucci et al. stationary conditional densities, normalization, and Beta-weight moments).
- [`Papers/arxiv_2401_08496/AuxQMoments.lean`](Papers/arxiv_2401_08496/AuxQMoments.lean): Appendix A & Section III.C (`P(Q | w)`, `P(Q)`, steady-state moments `⟨w Q⟩` and `⟨Q^2⟩`, and Ornstein–Uhlenbeck Gaussian convolution).
- [`Papers/arxiv_2401_08496/IndirectMeasurement.lean`](Papers/arxiv_2401_08496/IndirectMeasurement.lean): Section III (indirect coupling to `x`, confidence parameter, Onsager–Machlup excess EPR, nonlinear and linearised naïve protocols, formalization note witness for Section III.B / Fig. 4, and Bayesian indirect protocol).
- `## Formalization Notes`: Detailed statement discrepancies and formalization notes with Lean counterexample references.
