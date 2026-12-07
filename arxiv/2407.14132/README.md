# Formalization of `arXiv:2407.14132v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Reduced Data-Driven Turbulence Closure for Capturing Long-Term Statistics* by Rik Hoekstra, Daan Crommelin, and Wouter Edeling (`arXiv:2407.14132v2`, *Computers & Fluids* 285 (2024) 106469).

## Formalization Notes

Formalization notes on minor sign, denominator, and spectral-cutoff discrepancies in Rik Hoekstra, Daan Crommelin, and Wouter Edeling, *Reduced Data-Driven Turbulence Closure for Capturing Long-Term Statistics* (`arXiv:2407.14132v2`).

### 1. Surrogate Sign Convention Switch (Section 3.1 vs. Nudging and Appendices C–D)

- **Location**: Section 2.2 (Eq. (9)), Section 3.1 (Eqs. (22) and (25)) vs. Section 3.1.1 (Eqs. (31)–(32)), Appendix C, and Appendix D.
- **Note**: In the filtered LES vorticity equation (Eq. (9)), the surrogate enters with a minus sign ($-\tilde{r}$), yielding $\tau_i = -(\mathrm{d}Q_i^u/\mathrm{d}t)/(V_i, R_i P_i)$ in Eq. (25). In the predictor-corrector nudging update (Section 3.1.1, Eqs. (31)–(32)), the closed-form 4-QoI analytic surrogate formula in Appendix C, and the post-correction error derivations in Appendix D, the surrogate is added with a plus sign ($+\tilde{r}$), corresponding to $\tau_i = +(\mathrm{d}Q_i^u/\mathrm{d}t)/(V_i, R_i P_i)$. Consequently, the closed-form expression in Appendix C equals the exact negation of $\sum_j \tau_j P_j$ computed using Eq. (25).
- **Formalization & Witness**: Both conventions (`tauCoeff` and `tauForcingCoeff`) are formalized in `Papers/arxiv_2407_14132/TauOrthogonalSurrogate.lean` and `Papers/arxiv_2407_14132/TauOrthogonalAnalytic.lean`. Their exact sign relationship is proved in `Papers.arxiv_2407_14132.tauSurrogate_tauCoeff_band_eq_neg_bandAnalyticForcing` and `Papers.arxiv_2407_14132.tauSurrogate_tauCoeff_twoBand_eq_neg_fourQoIAnalyticForcing`, and witnessed on a non-degenerate two-dimensional field with nonzero $\Delta Q$ in `Papers.arxiv_2407_14132.bandWitness_tauCoeff_ne_bandAnalyticForcing`.

### 2. Sign Restriction on Dropping $\Delta Q_2^{n+1}$ in the Enstrophy Relative Error Bound (Appendix D)

- **Location**: Appendix D (post-correction enstrophy relative error bound).
- **Note**: From the intermediate upper bound on $|\epsilon|$ with denominator $4(1-c^2) S_{[0,15]}^{n+1^*} Z_{[0,15]}^{n+1^*} (Z_{[0,15]}^{n+1^*} + \Delta Q_2^{n+1})$, Appendix D drops $\Delta Q_2^{n+1}$ from the factor $(Z_{[0,15]}^{n+1^*} + \Delta Q_2^{n+1})$ to obtain the three-term upper bound. This step holds when $\Delta Q_2^{n+1} \ge 0$, because $Z_{[0,15]}^{n+1^*} + \Delta Q_2^{n+1} \ge Z_{[0,15]}^{n+1^*} > 0$. However, when $-Z_{[0,15]}^{n+1^*} < \Delta Q_2^{n+1} < 0$ (so that $Z_{HF[0,15]}^{n+1} = Z_{[0,15]}^{n+1^*} + \Delta Q_2^{n+1} > 0$), dropping $\Delta Q_2^{n+1}$ enlarges the denominator and strictly underestimates $|\epsilon|$ (for example, by a factor of $2$ at $\Delta Q_2^{n+1} = -Z_{[0,15]}^{n+1^*} / 2$).
- **Formalization & Counterexample**: The three-term upper bound is proved under the explicit hypothesis $0 \le \Delta Q_2^{n+1}$ in `Papers.arxiv_2407_14132.abs_enstrophyRelError_le_three_term`, and a concrete counterexample on the $65 \times 65$ spectral field `witnessPsi65`, `witnessOmega65` with $-Z < \Delta Q_2 < 0$ violating both the denominator-dropped bound and the three-term bound is proved in `Papers.arxiv_2407_14132.enstrophyRelError_drop_denom_counterexample_witness65`.

### 3. Denominator $|E|$ vs. $\sqrt{SZ}$ in the Third Term of the Enstrophy Bound (Appendix D)

- **Location**: Appendix D (post-correction enstrophy relative error bound).
- **Note**: Applying Cauchy-Schwarz $|E| \le \sqrt{SZ}$ to the cross term $2 |E \Delta Q_1 \Delta Q_2| / (4(1-c^2) S Z^2)$ naturally yields $\sqrt{SZ}$ in the denominator, whereas Appendix D writes $|E_{[0,15]}^{n+1^*}|$ in the denominator. Since $|E| \le \sqrt{SZ}$, whenever $E \ne 0$ and $\Delta Q_2 \ge 0$ the Appendix D expression is at least as large as the $\sqrt{SZ}$ bound and therefore holds as a valid upper bound; when $E = 0$ (orthogonal filtered streamfunction and vorticity), the $\sqrt{SZ}$ form avoids division by zero.
- **Formalization**: Both bounds are formalized in `Papers/arxiv_2407_14132/TauOrthogonalErrorBound.lean`: `Papers.arxiv_2407_14132.abs_enstrophyRelError_le_three_term_cs` establishes the unconditional Cauchy-Schwarz bound for $\Delta Q_2 \ge 0$, and `Papers.arxiv_2407_14132.abs_enstrophyRelError_le_three_term` establishes the Appendix D bound under the additional non-degeneracy hypothesis $E \ne 0$.

### 4. Minimum Wavenumber Norm $k_{\min}^2 = 241$ vs. $16^2 = 256$ on the Round Band $[16, 21]$ (Appendix D)

- **Location**: Section 2.3 (Eqs. (13)–(14)) and Appendix D (energy relative error bound on the round band $[16, 21]$).
- **Note**: Section 2.3 defines the round wavenumber bin $[l, m]$ as $\{\mathbf{k} \in \mathbb{Z}^2 \mid l - \tfrac{1}{2} \le \sqrt{k_1^2 + k_2^2} < m + \tfrac{1}{2}\}$. For $[16, 21]$, the condition $\sqrt{k_1^2 + k_2^2} \ge 15.5$ is equivalent to $k_1^2 + k_2^2 \ge 240.25$, i.e., $k_1^2 + k_2^2 \ge 241$ for integer wavenumbers. Appendix D sets $k_{\min} = 16$ ($1/k_{\min}^2 = 1/256$), which underestimates $1/\|\mathbf{k}\|_2^2$ on lattice modes inside the annulus with $241 \le k_1^2 + k_2^2 < 256$, such as $\mathbf{k} = (15, 4)$ where $15^2 + 4^2 = 241 > 240.25$.
- **Formalization & Witness**: `Papers/arxiv_2407_14132/SpectralDiscretization.lean` proves that the mode $(15, 4)$ lies in the discrete round filter $\hat{R}_{[16,21]}$ on the $65 \times 65$ grid (`Papers.arxiv_2407_14132.mode_15_4_mem_roundFilter_65_16_21`) and establishes the sharp bound $|F| \le (1/241) S$ (`Papers.arxiv_2407_14132.invLaplacian_bound_16_21`), which is used in `Papers/arxiv_2407_14132/TauOrthogonalErrorBound.lean` to prove `Papers.arxiv_2407_14132.abs_energyRelError_le_six_term_16_21`.

### 5. Sign Restriction on Dropping $\Delta Q_1^{n+1}$ in the Energy Relative Error Bound (Appendix D)

- **Location**: Appendix D (post-correction energy relative error bound).
- **Note**: Analogously to the enstrophy bound in Note 2, passing from the intermediate post-correction energy relative error bound (whose denominator contains the factor $E + \Delta Q_1^{n+1}$) to the six-term upper bound by dropping $\Delta Q_1^{n+1}$ from $E + \Delta Q_1^{n+1}$ requires the non-negativity condition $0 \le \Delta Q_1^{n+1}$, so that $E + \Delta Q_1^{n+1} \ge E > 0$. When $-E < \Delta Q_1^{n+1} < 0$, dropping $\Delta Q_1^{n+1}$ enlarges the denominator and can strictly underestimate $|\epsilon|$.
- **Formalization**: `Papers/arxiv_2407_14132/TauOrthogonalErrorBound.lean` makes this hypothesis explicit (`hdQ₀ : 0 ≤ dQ₀`) in `Papers.arxiv_2407_14132.abs_energyRelError_le_six_term`, `Papers.arxiv_2407_14132.abs_energyRelError_le_six_term_0_15`, and `Papers.arxiv_2407_14132.abs_energyRelError_le_six_term_16_21`.

## Source & Attribution

- **Title**: *Reduced Data-Driven Turbulence Closure for Capturing Long-Term Statistics*
- **Author(s)**: Rik Hoekstra, Daan Crommelin, Wouter Edeling
- **Copyright**: Copyright © 2024 Rik Hoekstra, Daan Crommelin, Wouter Edeling (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.14132v2 (`arXiv:2407.14132v2`); DOI: https://doi.org/10.1016/j.compfluid.2024.106469; *Computers & Fluids* 285 (2024) 106469
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

- **Axioms**: Every declaration in `Papers.arxiv_2407_14132` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.
- **Mathematical coverage**: Formalizes the continuous two-dimensional forced barotropic vorticity-streamfunction PDE, the filtered large-eddy simulation (LES) decomposition and exact subgrid-scale (SGS) tendency, the continuous time-derivative ODE derivation for scale-selective quantities of interest (QoIs), the $257 \times 257$ and $65 \times 65$ discrete Fourier spectral discretization with sharp square, round band, and Gaussian filters, the general $d$-QoI tau-orthogonal surrogate projection and nudging scheme, the two-disjoint-band 4-QoI block-diagonal linear systems and closed-form analytic surrogate, the physics-based Smagorinsky eddy-viscosity closure and its vorticity-form curl reduction, the pseudospectral 3/2 dealiasing theorem, the classical fourth-order Runge-Kutta (RK4) stage equations, $90^\circ$ grid rotation symmetries, empirical Kolmogorov-Smirnov distance and sample Pearson correlation metrics, and the post-correction relative error identities and upper bounds for enstrophy and energy (Sections 2–4 and Appendices A–D).
- **Experimental scope**: Section 5 and Appendix E present numerical PDE integrations, neural-network training runs, and GPU wall-clock benchmarks rather than mathematical theorems; the statistical evaluation metrics and symmetry transformations used in those experiments are formalized in `DealiasingAndMetrics.lean`.

## Module Map

All declarations live inside `namespace Papers.arxiv_2407_14132` and are re-exported by `Papers/arxiv_2407_14132.lean`:

1. `Papers/arxiv_2407_14132/BarotropicVorticity.lean`
   - Continuous 2D forced barotropic vorticity-streamfunction system (Section 2, Eqs. (1)–(3)), filtered LES decomposition (Section 2.2, Eqs. (6)–(9)), $2\pi$-periodic cosine forcing $F = 2^{3/2} \cos(5x)\cos(5y)$, spin-up initial condition (Appendix A), explicit steady-state solution witness (`isBarotropicVorticitySol_steadyForcing`), and abstract Hilbert-space QoI time-derivative ODEs (Section 3.1, Eqs. (18)–(22)).
2. `Papers/arxiv_2407_14132/SpectralDiscretization.lean`
   - Normalized discrete $L^2$ inner-product space `GridField2D N` on $(\mathbb{Z}/N\mathbb{Z})^2$, 2D discrete Fourier transform and Parseval identities (Section 2.1, Eq. (4); Section 2.3, Eq. (12)), sharp square cutoff filter $\hat{R}_C$ (Section 2.2, Eq. (5)), round band filters $\hat{R}_{[0,15]}$ and $\hat{R}_{[16,21]}$ (Section 2.3, Eqs. (13)–(16)) with disjointness and containment in $[-32, 32]^2$, Gaussian filter $\hat{G}$ (Section 3.2, Eq. (34)) and its exact inverse, discrete Laplacian $\hat{\nabla}^2$ and inverse Laplacian $\hat{\nabla}^{-2}$, discrete spectral moment inequality, and sharp inverse-Laplacian bounds on $[0, 15]$ and $[16, 21]$.
3. `Papers/arxiv_2407_14132/TauOrthogonalSurrogate.lean`
   - General $d$-QoI tau-orthogonal surrogate ansatz (Section 3.1, Eq. (17)), orthogonality constraint (Eq. (23)), decoupled QoI ODE (Eqs. (24)–(25)), linear system characterization for pattern coefficients (Eqs. (26)–(28)), nudging step $\Delta t$ cancellation (Section 3.1.1, Eqs. (30)–(32)), and single-band 2-QoI orthogonal projection block.
4. `Papers/arxiv_2407_14132/TauOrthogonalAnalytic.lean`
   - Two-disjoint-band 4-QoI block-diagonal $3 \times 3$ linear systems (Section 3.1, Eq. (28); Appendix C), existence and uniqueness under non-vanishing band discriminants, closed-form 4-QoI analytic surrogate (Appendix C), degrees-of-freedom compression ratio $N_{LF}^2 / d > 1000$, and concrete non-degenerate instantiation (`witnessPsi65`, `witnessOmega65`) on `GridField2D 65`.
5. `Papers/arxiv_2407_14132/SmagorinskyClosure.lean`
   - Planar strain-rate tensor $\bar{S}_{ij}$, trace-free streamfunction representation, Lilly-Kolmogorov constant $C_s = \pi^{-1}(3 C_k / 2)^{-3/4}$, eddy viscosity $\nu_s(\bar{\omega}, \bar{\psi})$, and exact 2D tensor divergence curl reduction to vorticity form (Section 4, Eqs. (35)–(40)).
6. `Papers/arxiv_2407_14132/DealiasingAndMetrics.lean`
   - Pseudospectral 3/2 dealiasing rule proving alias-free recovery of quadratic products without Fourier wrap-around (Appendix B, `dealiasedMul_alias_free`), classical fourth-order Runge-Kutta stage equations (Section 2.1, `rk4Tableau`), $90^\circ$ discrete grid rotation symmetries (Section 5.2.1), empirical Kolmogorov-Smirnov distance (Section 5.1.2, Eq. (41), `empiricalKSDist`), and sample Pearson correlation (`samplePearsonCorr`).
7. `Papers/arxiv_2407_14132/TauOrthogonalErrorBound.lean`
   - Post-correction enstrophy and energy identities and relative error upper bounds (Appendix D), generalized-angle Gram discriminant bound, concrete $65 \times 65$ spectral bounds, and counterexamples to dropping negative $\Delta Q_2$ denominators.
