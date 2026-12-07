# An Integro-Differential Model of Cadmium Yellow Photodegradation (`arXiv:2411.06997v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, well-posedness and regularity theory, explicit predictor–corrector discretization, global convergence analysis, simulation observables, and sensitivity analysis from Maurizio Ceseri, Roberto Natalini, and Mario Pezzella, *An Integro-differential Model of Cadmium Yellow Photodegradation* (`arXiv:2411.06997v1`).

## Formalization Notes

- **Paper**: Maurizio Ceseri, Roberto Natalini, and Mario Pezzella, *An Integro-differential Model of Cadmium Yellow Photodegradation*, `arXiv:2411.06997v1` (https://arxiv.org/abs/2411.06997v1; DOI: https://doi.org/10.1137/24m1709704, *SIAM Journal on Applied Mathematics* 85(6), 2591–2610, 2025).
- **Compiled source**: `Ceseri_Natalini_Pezzella_Preprint.tex`.

Four statement discrepancies in Sections 2 and 3—together with proportional-absorptivity scaling, regime qualifications, and OAT finite-difference conventions in Sections 4 and 5—of `arXiv:2411.06997v1` are documented below. For items 1–4 and the regime-sharpness results in item 6, `Papers/arxiv_2411_06997/Counterexamples.lean` provides compiling counterexamples under standard Lean axioms on genuine analytical carriers satisfying the remaining assumptions of the source text, while the companion modules establish the corresponding amended and non-quasimonotone results.

---

### 1. Premature Dimensionless Factor $\mu$ in the Dimensional Beer–Lambert Intensity (Equation (2.3))

- **Location**: Section 2, Equation (2.3) (`Ceseri_Natalini_Pezzella_Preprint.tex:172`), compared with Subsection 2.1, Equations (2.4) (`line 187`) and (2.7)–(2.8) (`lines 208–213`).
- **Source statement**: Equation (2.3) writes the dimensional normalized intensity with a factor $\mu$ inside the Beer–Lambert exponential,
  $$\hat{I}\!\left(\lambda, \int_0^z c(\zeta, t)\,d\zeta\right) = \frac{I_0(\lambda)}{I_{\mathrm{ref}}} \exp\!\left\{ -\mu \left( (\varepsilon_c(\lambda) - \varepsilon_g(\lambda)) \int_0^z c(\zeta, t)\,d\zeta + \varepsilon_g(\lambda) C_0(z) \right) \right\},$$
  even though the dimensionless optical-depth parameter $\mu = L c^{\mathrm{ref}} \varepsilon_g^{\mathrm{ref}}$ is only introduced afterward in Equation (2.4) (`line 187`) and appears linearly in the rescaled intensity Equation (2.8) (`line 213`). (In addition, Equation (2.6) at `lines 197–199` writes $\lambda_0$ for the lower cutoff wavelength $\lambda_m$ of Equation (2.5) at `line 191`.)
- **Discrepancy and compiling counterexample**: Under the linear rescalings (2.5)–(2.6), substituting $z = L\tilde{z}$, $c = c^{\mathrm{ref}}\tilde{c}$, and $\varepsilon_g = \varepsilon_g^{\mathrm{ref}}\tilde{\varepsilon}_g$ already produces one factor of $L c^{\mathrm{ref}} \varepsilon_g^{\mathrm{ref}} = \mu$ (`isDimSolutionLiteral_iff_isContinuousSolution_adimConc`), so retaining $\mu$ inside Equation (2.3) yields attenuation factor $\mu^2$ rather than $\mu$. Theorem `Papers.arxiv_2411_06997.exists_isDimSolution_not_isDimSolutionLiteral` (`Counterexamples.lean`) constructs strictly positive physical scales with $\mu = 2$ and constant positive smooth profiles $w, I_0, \varepsilon_c, \varepsilon_g$ for which the classical dimensional solution `c` satisfies `IsDimSolution` and rescales via `adimConc` to `IsContinuousSolution` with parameter $\mu$, yet fails `IsDimSolutionLiteral`.
- **Formalized statement**: Omitting the premature factor $\mu$ from the dimensional Beer–Lambert exponent (`dimIntensity` and `IsDimSolution` in `DimensionalModel.lean`) gives exact bidirectional equivalence with the dimensionless system (2.7)–(2.8) (`isDimSolution_iff_isContinuousSolution_adimConc` and `isContinuousSolution_iff_isDimSolution_dimConc`).

---

### 2. Sign Hypothesis $\xi w(z_j) \ge 0$ and Zero-Irradiance Accumulator in Theorem 3.1

- **Location**: Section 3, Theorem 3.1 (`Ceseri_Natalini_Pezzella_Preprint.tex:244-246`) and its proof (`lines 247–249`).
- **Source statement**: Theorem 3.1 assumes only that $I(\lambda) \ge 0$ for all $\lambda \in [0, 1]$ and asserts that $\{c_n^j\}_{n \in \mathbb{N}_0}$ in Equation (3.10) is strictly positive and non-increasing with respect to $n$ for every $j$. In the proof (`line 248`), the text further states that $\beta_n^{j,l}$ and $\beta_{n+1}^{j,l}$ are strictly positive and hence $\gamma_{n+1}^j > 0$ for all $n$ and $j$.
- **Discrepancy and compiling counterexamples**:
  1. When $I \equiv 0$ on $[0, 1]$ (which satisfies $I(\lambda) \ge 0$ for all $\lambda \in [0, 1]$ together with strictly positive physical parameters $\xi = 1$, $\mu = 1$ and strictly positive profiles $w \equiv 1$, $\varepsilon_\nu \equiv 1$, $\varepsilon_g \equiv 1$), one has $\beta_n^{j,l} = 0$ and $\gamma_{n+1}^j = 0$, witnessed by `Papers.arxiv_2411_06997.pcGamma_zero_irradiance` and `Papers.arxiv_2411_06997.pcLiteralGamma_zero_irradiance` (`Counterexamples.lean`).
  2. The theorem statement omits the sign hypothesis $\xi w(z_j) \ge 0$; when $\xi w(z_j) < 0$ and $I(\lambda) > 0$, the sequence strictly increases in $n$, witnessed by `Papers.arxiv_2411_06997.exists_not_antitone_pcLiteralSol` (`Counterexamples.lean`).
- **Formalized statement**: Unconditional strict positivity holds for arbitrary real parameters (`pcSol_pos`, `pcLiteralSol_pos`, `predOnlySol_pos` in `PredictorCorrector.lean`). Replacing strict accumulator positivity $\gamma_{n+1}^j > 0$ by nonnegativity $\gamma_{n+1}^j \ge 0$ (`pcGamma_nonneg`) and adding the explicit sign condition $0 \le \xi w(z_j)$ yields time antitonicity for all grid steps (`pcSol_antitone`, `pcLiteralSol_antitone`, `predOnlySol_antitone`).

---

### 3. Degenerate $j = 0$ Surface Boundary Term in Equation (3.10) Breaking Quadratic Convergence

- **Location**: Section 3, Equation (3.10) (`Ceseri_Natalini_Pezzella_Preprint.tex:231-232`) and Theorem 3.2 (`lines 254–260`).
- **Source statement**: In the corrector stages (3.10), the spatial integral $\int_0^{z_j} c(\zeta, t_n)\,d\zeta$ is approximated for all $j = 0, \dots, N_z$ (`line 237`) by
  $$\frac{\Delta z}{2}\left(c_n^0 + 2\sum_{r=1}^{j-1} c_n^r + c_n^j\right),$$
  and Theorem 3.2 claims $\max_{0 \le j \le N_z,\, 0 \le n \le N_t} \lvert c(z_j, t_n) - c_n^j\rvert \le \Theta (\Delta z^2 + \Delta t^2 + \Delta\lambda^2)$.
- **Discrepancy and compiling counterexample**: At the illuminated surface node $j = 0$ ($z_0 = 0$), the exact spatial integral is $\int_0^0 c(\zeta, t_n)\,d\zeta = 0$, whereas the literal expression with empty middle sum $\sum_{r=1}^{-1} c_n^r = 0$ evaluates to $(\Delta z / 2)(c_n^0 + c_n^0) = \Delta z \cdot c_n^0$ (`spatialLiteralSum_zero` in `PredictorCorrector.lean`). This introduces an $\Omega(\Delta z)$ error in the surface optical depth, which forces $\lvert c(0, 1) - c_{N_t}^0\rvert = \Omega(\Delta z)$ whenever $F'(I(0)) \ne 0$ (whereas $I(0) = 1$ is a critical point $F'(1) = 0$). Theorem `Papers.arxiv_2411_06997.exists_contDiff_not_pcLiteralSol_quadratic_bound` (`Counterexamples.lean`) proves that for strictly positive parameters $\xi = 1$, $\mu = 1$ and constant strictly positive smooth profiles $w \equiv 1$, $I \equiv 1/2$, $\varepsilon_\nu \equiv 1$, $\varepsilon_g \equiv 1$, no constant $\Theta > 0$ satisfies the quadratic bound of Theorem 3.2 for the literal scheme `pcLiteralSol`.
- **Formalized statement**: Defining the composite spatial trapezoidal sum `spatialTrapSum` to vanish at $j = 0$ (agreeing with `intervalIntegral.compositeTrapezoidal` on $[0, z_j]$ for every $j \ge 1$) produces the repaired scheme `pcSol` (`PredictorCorrector.lean`), which achieves full second-order spatial accuracy (`IsVIESolution.exists_abs_spatial_integral_sub_spatialTrapSum_le` in `Regularity.lean`).

---

### 4. Profile Regularity ($C^2$ vs. $C^1$) Required for Second-Order Convergence in Theorem 3.2

- **Location**: Subsection 3.1, Theorem 3.2 (`Ceseri_Natalini_Pezzella_Preprint.tex:254-260`).
- **Source statement**: Theorem 3.2 assumes only that $I(\lambda)$ is continuously differentiable ($C^1$) on $\Omega = [0, 1]$ (with no regularity assumptions stated on $w, \varepsilon_\nu, \varepsilon_g$) and concludes a global second-order error bound $\Theta(\Delta z^2 + \Delta t^2 + \Delta\lambda^2)$.
- **Discrepancy and compiling counterexamples**: Even for the $j = 0$-repaired scheme `pcSol`, $C^1([0, 1])$ regularity does not suffice for an $O(\Delta\lambda^2)$ composite trapezoidal quadrature error on $[0, 1]$: a $1$-periodic lacunary $C^1$ profile whose Fourier frequencies align with mesh multiples $N_\lambda = 4^m$ exhibits an $\Omega(N_\lambda^{-3/2}) = \Omega(\Delta\lambda^{3/2})$ quadrature residual. In `Counterexamples.lean`:
  1. `Papers.arxiv_2411_06997.exists_contDiff_one_irradiance_not_pcSol_quadratic_bound` constructs a strictly positive profile $I \in C^1([0, 1])$ alongside constant positive smooth profiles $w \equiv 1$, $\varepsilon_\nu \equiv 1$, $\varepsilon_g \equiv 1$ ($\xi = \mu = 1$) for which `pcSol` violates the quadratic error bound along $N_\lambda = 4^m$.
  2. `Papers.arxiv_2411_06997.exists_contDiff_one_absorpG_not_pcSol_quadratic_bound` constructs constant strictly positive smooth $w \equiv 1$, $I \equiv 1$ and constant nonnegative smooth $\varepsilon_\nu \equiv 0$ ($\varepsilon_\nu \ge 0$) alongside a strictly positive profile $\varepsilon_g \in C^1([0, 1])$ ($\xi = \mu = 1$) for which `pcSol` likewise violates the quadratic error bound, confirming that second-order regularity is also required on the auxiliary profiles.
- **Formalized statement**: Under $C^2([0, 1])$ regularity on $w, I, \varepsilon_\nu, \varepsilon_g$ (`ContDiffOn ℝ 2 ... (Icc 0 1)`), Theorem `Papers.arxiv_2411_06997.IsContinuousSolution.exists_pcSol_quadratic_error_bound` (`Convergence.lean`) proves the uniform global second-order bound $\max_{j, n} \lvert c(z_j, t_n) - c_n^j\rvert \le \Theta(\Delta z^2 + \Delta t^2 + \Delta\lambda^2)$, while under $C^1([0, 1])$ regularity Theorem `Papers.arxiv_2411_06997.IsContinuousSolution.exists_predOnlySol_linear_error_bound` establishes uniform global first-order convergence $\Theta(\Delta z + \Delta t + \Delta\lambda)$ for the solo predictor `predOnlySol`.

---

### 5. Section 4 Proportional Sulfate Absorptivity Scaling ($\varepsilon_g = \nu^{-1} \varepsilon_c$)

- **Location**: Section 4, Test 1 (BCT) and Test 2 (APT, Table 4) (`Ceseri_Natalini_Pezzella_Preprint.tex:318-321, 367, 448, 454-465`), compared with Subsection 2.1 (`lines 198–204`).
- **Source statement**: After dropping tildes at `line 204`, Equation (4.14) (`line 319`) computes the dimensionless $CdS$ molar absorptivity $\varepsilon_c(\lambda) = -\frac{\log(R(\lambda))}{c^{\mathrm{ref}} L_c} \frac{1}{\varepsilon_c^{\mathrm{ref}}}$ on $\lambda \in \Omega = [0, 1]$, and `line 321` (repeated at `line 448`) sets $\varepsilon_g(\lambda) = \nu^{-1}\varepsilon_c(\lambda)$ with $\nu = \varepsilon_c^{\mathrm{ref}} / \varepsilon_g^{\mathrm{ref}}$ (Figure 3 caption at `line 367` writes $\varepsilon_g(\lambda) = 4\varepsilon_c(\lambda)$ at $\nu = 1/4$).
- **Formalized statements**: Because the tilde-dropped notation leaves open whether $\varepsilon_g = \nu^{-1}\varepsilon_c$ is imposed on the already normalized dimensionless profile $\tilde{\varepsilon}_c$ or on the dimensional molar absorptivity $\varepsilon_g^{\mathrm{dim}}$ before dividing by $\varepsilon_g^{\mathrm{ref}} = \nu^{-1}\varepsilon_c^{\mathrm{ref}}$, `ExperimentsAndSensitivity.lean` proves both identities:
  1. `bctAbsorpG` and `adimAbsorpDiff_bctAbsorpG` formalize the literal Section 4 substitution $\tilde{\varepsilon}_g = \nu^{-1}\tilde{\varepsilon}_c$, yielding $\tilde{\varepsilon}_\nu(\lambda) = (\nu - \nu^{-1})\tilde{\varepsilon}_c(\lambda)$ (at $\nu = 1/4$, $-\frac{15}{4}\tilde{\varepsilon}_c(\lambda)$ via `adimAbsorpDiff_bctNu_bctAbsorpG`).
  2. `adimAbsorpG_of_proportional_dim`, `adimAbsorpDiff_of_proportional_dim`, and `adimAbsorpDiff_bctNu_self` show that if instead $\varepsilon_g^{\mathrm{dim}}(\lambda) = \nu^{-1}\varepsilon_c^{\mathrm{dim}}(\lambda)$ in dimensional units with reference scaling $\varepsilon_g^{\mathrm{ref}} = \nu^{-1}\varepsilon_c^{\mathrm{ref}}$, then the normalized functions satisfy $\tilde{\varepsilon}_g = \tilde{\varepsilon}_c$ and $\tilde{\varepsilon}_\nu(\lambda) = (\nu - 1)\tilde{\varepsilon}_c(\lambda)$ (at $\nu = 1/4$, $-\frac{3}{4}\tilde{\varepsilon}_c(\lambda)$).
  3. **Table 4 ($\mathrm{APT}$) rounding**: For $\varepsilon_c^{\mathrm{ref}} = 1.64 \cdot 10^5\,\mathrm{cm}^2\,\mathrm{mol}^{-1}$ and $\nu \in \{1, 1/2, 1/4, 1/8, 1/16\}$, Table 4 (`Ceseri_Natalini_Pezzella_Preprint.tex:454-465`) prints 3-significant-digit rounded entries $\varepsilon_g^{\mathrm{ref}} = 1.32 \cdot 10^6$ and $2.64 \cdot 10^6$ for $\nu = 1/8$ and $1/16$ (which yield $\varepsilon_c^{\mathrm{ref}} / \varepsilon_g^{\mathrm{ref}} = 41/330 \neq 1/8$ and $41/660 \neq 1/16$) instead of the exact multiples $8 \cdot 1.64 \cdot 10^5 = 1.312 \cdot 10^6$ and $16 \cdot 1.64 \cdot 10^5 = 2.624 \cdot 10^6$. Theorem `apt_nu_table_checks` (`ExperimentsAndSensitivity.lean`) verifies the exact ratios $\nu \in \{1, 1/2, 1/4, 1/8, 1/16\}$ using the unrounded values `1.312e6` and `2.624e6`, while `apt_nu_table_printed_checks` records the exact rational ratios `41 / 330` and `41 / 660` for the printed Table 4 entries `1.32e6` and `2.64e6`.

---

### 6. Quasimonotone Regime ($0 \le \varepsilon_\nu$, $I \in [0, 1]$) vs. the BCT $\nu = 1/4$ Regime in Sections 4–5

- **Location**: Section 4 (APT and WPT, `Ceseri_Natalini_Pezzella_Preprint.tex:450, 565`) and Section 5 (OAT Sensitivity Analysis, `lines 618–626`).
- **Source context**: The paper observes monotonicity empirically in its numerical simulations (`lines 450, 565, 626`) around the BCT parameters $(\nu_0, \mu_0, \xi_0) = (1/4, 153, 3700)$, without stating universal monotonicity theorems. Note that at $\nu = 1/4$, `adimAbsorpDiff` is strictly negative under both proportional-absorptivity conventions above.
- **Sharpness and non-quasimonotone results**:
  1. In general, the parameter comparison theorems `IsVIESolution.anti_water`, `IsVIESolution.mono_mu`, `IsVIESolution.mono_absorpG`, and `IsVIESolution.mono_absorpDiff` (and hence `wptConstWater_conc_le_bct`, `continuousRelOverallConc_monotoneOn_mu`, and `continuousRelOverallConc_monotoneOn_nu`) genuinely require $I \in [0, 1]$ and $0 \le \varepsilon_\nu$: `Counterexamples.lean` proves that for $I \equiv 4 > 1$ (photoinhibition) both $\mu$-monotonicity (`exists_not_mono_mu_of_irradiance_gt_one`) and $\nu$-monotonicity (`exists_not_mono_nu_of_irradiance_gt_one`) reverse, and that at $\nu = 1/4$ (`adimAbsorpDiff < 0`) general water antitonicity fails (`exists_not_anti_water_of_absorpDiff_neg`).
  2. Complementing the quasimonotone results, `ExperimentsAndSensitivity.lean` establishes results that hold **directly at $\nu = 1/4$** (`adimAbsorpDiff < 0`): unconditional $\xi$-antitonicity (`continuousRelOverallConc_antitoneOn_xi`, witnessed at BCT parameters in `continuousRelOverallConc_oat_bct_xi_witness`), nonnegativity of the physical optical depth $\nu \varepsilon_c m + (z - m)\varepsilon_g \ge 0$ for all $\nu \ge 0$ (`adimAbsorpDiff_optical_depth_nonneg`) yielding the $\mu = 0 \le \mu$ attenuation comparison (`IsVIESolution.zero_mu_le_of_adimAbsorpDiff`, `continuousRelOverallConc_zero_mu_le`), and non-quasimonotone WPT dominance (`wptConstWater_conc_le_bct_of_rate_bound`, witnessed at $\nu = 1/4$ in `wptConstWater_conc_le_bct_nu_quarter_witness`).

---

### 7. Section 5 OAT Backward Finite-Difference Quotient Denominator

- **Location**: Section 5, OAT finite-difference formulas (`Ceseri_Natalini_Pezzella_Preprint.tex:621-623`).
- **Source statement and formalization**: The displayed OAT formula writes $\frac{\mathcal{C}(\theta_0 \pm \delta_\theta^{k+1}) - \mathcal{C}(\theta_0 \pm \delta_\theta^k)}{\delta_\theta^{k+1} - \delta_\theta^k}$ with denominator $+\,(\delta_\theta^{k+1} - \delta_\theta^k)$ in both branches, which negates the backward finite-difference approximation to $\partial \mathcal{C} / \partial \theta$ for the $-$ branch. `oatFiniteDiffMinus` in `ExperimentsAndSensitivity.lean` uses the signed step denominator $(\theta_0 - \delta_{\theta_0}^{k+1}) - (\theta_0 - \delta_{\theta_0}^k) = -(\delta_{\theta_0}^{k+1} - \delta_{\theta_0}^k)$ so that `oatFiniteDiffPlus` and `oatFiniteDiffMinus` both match the sign of $\partial \mathcal{C} / \partial \theta$.

## Source & Attribution

- **Title**: *An Integro-Differential Model of Cadmium Yellow Photodegradation*
- **Author(s)**: Maurizio Ceseri, Roberto Natalini, Mario Pezzella
- **Copyright**: Copyright © 2025 Maurizio Ceseri, Roberto Natalini, Mario Pezzella (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.06997v1 (`arXiv:2411.06997v1`); DOI: https://doi.org/10.1137/24m1709704; *SIAM Journal on Applied Mathematics* 85(6), 2591–2610 (2025).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All continuous and discrete equations, analytical properties, parameter identities, observables, and theorems in Sections 1–5 of `Ceseri_Natalini_Pezzella_Preprint.tex` are formalized in `namespace Papers.arxiv_2411_06997`, including the global second-order convergence proof omitted as technical in Subsection 3.1 (`Ceseri_Natalini_Pezzella_Preprint.tex:252-260`). Empirical figure curves and floating-point simulation tables in Sections 3–5 are not re-generated as numerical arrays; their underlying analytical definitions, parameter bounds, and monotonicity properties are proved symbolically.
- **Formalization notes and statement repairs**: Statement discrepancies and regime qualifications across Sections 2–5 are documented collegially in `## Formalization Notes` alongside compiling counterexamples in `Papers/arxiv_2411_06997/Counterexamples.lean` and amended/non-quasimonotone theorems in the companion modules.

## Module Map

| Module | Contents |
|:--- |:--- |
| `PaperLib/NumericalAnalysis/Quadrature/LeftEndpoint.lean` | Reusable composite left-endpoint Riemann quadrature (`Quadrature.compositeLeftEndpointSum`), Peano-kernel identity, first-order $O((b-a)^2/n)$ error bounds, and Lipschitz stability on `[a, b]`. |
| `Papers/arxiv_2411_06997/DimensionalModel.lean` | Section 1–2 physical constants (`photonEnergy`, CdS cutoff wavelength bounds), Eilers–Peeters function `eilersPeeters` and right inverse `eilersPeetersInv`, mass-conserving PDS `IsPDSSolution`, Beer–Lambert dimensional model `IsDimSolution` (and literal variant `IsDimSolutionLiteral`), rescaling operators, and bidirectional equivalence `isDimSolution_iff_isContinuousSolution_adimConc`. |
| `Papers/arxiv_2411_06997/ContinuousModel.lean` | Dimensionless PDE `IsContinuousSolution`, implicit Volterra integral equation `IsVIESolution`, equivalence `isContinuousSolution_iff_isVIESolution`, strict positivity, exponential a priori bounds, and time antitonicity. |
| `Papers/arxiv_2411_06997/WellPosedness.lean` | Contraction-based Picard iteration `picardIter`, global existence and uniqueness of `continuousSol` (`isContinuousSolution_continuousSol`, `IsContinuousSolution.eq_on_Icc`), vanishing-humidity decoupling (`barrierConc`), and parameter comparison theorems (`anti_xi`, `anti_water`, `mono_mu`, `mono_absorpDiff`). |
| `Papers/arxiv_2411_06997/PredictorCorrector.lean` | Uniform grid `meshStep`/`meshNode`, explicit Predictor–Corrector discretization `pcSol` (repaired $j = 0$ spatial trapezoidal sum), literal scheme `pcLiteralSol`, solo predictor `predOnlySol`, unconditional strict positivity, and time antitonicity (`pcSol_antitone`, `pcLiteralSol_antitone`, `predOnlySol_antitone`). |
| `Papers/arxiv_2411_06997/Regularity.lean` | Interior $C^2$ temporal and spatial regularity of Volterra solutions (`IsVIESolution.contDiffOn_time`, `IsVIESolution.contDiffOn_space`) and uniform single-panel/composite trapezoidal and left-endpoint quadrature error bounds. |
| `Papers/arxiv_2411_06997/ExperimentsAndSensitivity.lean` | Subsection 3.1 benchmark problem (`isContinuousSolution_toy`), discrete $L^1$ error `meanSpaceTimeError` and `expOrderOfConvergence`, reflectance-to-absorptivity transform `absorpFromReflectance`, BCT proportional-absorptivity identities (`adimAbsorpDiff_bctAbsorpG`, `adimAbsorpDiff_of_proportional_dim`), BCT parameter checks (`bctNu_eq`, `bctMu_bounds`, `bctXi_cm_bounds`), `separationFront` and `logSeparationFit`, APT/UVT/WPT observables (`IsVIESolution.mono_absorpG`, `discreteCumulativeConc`, `continuousCumulativeConc`, `wptConstWater_conc_le_bct_of_rate_bound`), and Section 5 sensitivity observable `continuousRelOverallConc` with OAT monotonicity and non-quasimonotone $\nu = 1/4$ bounds. |
| `Papers/arxiv_2411_06997/Convergence.lean` | Global $L^\infty$ and $L^1$ discretization error metrics, first-order convergence of `predOnlySol` for $C^1$ data (`IsContinuousSolution.exists_predOnlySol_linear_error_bound`), repaired second-order convergence of `pcSol` for $C^2$ data (`IsContinuousSolution.exists_pcSol_quadratic_error_bound`), dyadic reference-grid error bound, toy-problem specializations, and non-local spatial variation under uniform data (`const_water_spatial_variation`). |
| `Papers/arxiv_2411_06997/Counterexamples.lean` | Compiling counterexamples on genuine analytical carriers establishing the Section 2–3 discrepancies and Section 4–5 quasimonotone hypothesis sharpness in `## Formalization Notes`. |
