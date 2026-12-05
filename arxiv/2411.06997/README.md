# An Integro-Differential Model of Cadmium Yellow Photodegradation (`arXiv:2411.06997v2`)

Lean 4 formalization of the mathematical models, well-posedness and regularity theory, explicit predictor–corrector discretization, global convergence analysis, simulation observables, and sensitivity analysis from Maurizio Ceseri, Roberto Natalini, and Mario Pezzella, *An Integro-differential Model of Cadmium Yellow Photodegradation* (`arXiv:2411.06997v2`).

## Formalization Notes

- **Paper**: Maurizio Ceseri, Roberto Natalini, and Mario Pezzella, *An Integro-differential Model of Cadmium Yellow Photodegradation*, `arXiv:2411.06997v2` (https://arxiv.org/abs/2411.06997v2; DOI: https://doi.org/10.1137/24m1709704, *SIAM Journal on Applied Mathematics* 85(6), 2591–2610, 2025).
- **Compiled source**: `Ceseri_Natalini_Pezzella_Preprint.tex`.

Four statement discrepancies in Sections 2 and 3 of `arXiv:2411.06997v2` were identified during formalization. For each item below, `Papers/arxiv_2411_06997/Counterexamples.lean` provides a compiling counterexample under standard Lean axioms on genuine analytical carriers satisfying the remaining assumptions of the source text, while the companion modules establish the corresponding amended statement.

---

### 1. Premature Dimensionless Factor $\mu$ in the Dimensional Beer–Lambert Intensity (Equation (2.2))

- **Location**: Section 2, Equation (2.2) (`Ceseri_Natalini_Pezzella_Preprint.tex:172`), compared with Subsection 2.1, Equations (2.3) (`line 187`) and (2.6)–(2.7) (`lines 208–213`).
- **Source statement**: Equation (2.2) writes the dimensional normalized intensity with a factor $\mu$ inside the Beer–Lambert exponential,
  $$\hat{I}\!\left(\lambda, \int_0^z c(\zeta, t)\,d\zeta\right) = \frac{I_0(\lambda)}{I_{\mathrm{ref}}} \exp\!\left\{ -\mu \left( (\varepsilon_c(\lambda) - \varepsilon_g(\lambda)) \int_0^z c(\zeta, t)\,d\zeta + \varepsilon_g(\lambda) C_0(z) \right) \right\},$$
  even though the dimensionless optical-depth parameter $\mu = L c^{\mathrm{ref}} \varepsilon_g^{\mathrm{ref}}$ is only introduced afterward in Equation (2.3) (`line 187`) and appears linearly in the rescaled intensity Equation (2.7) (`line 213`). (In addition, Equation (2.5) at `lines 197–199` writes $\lambda_0$ for the lower cutoff wavelength $\lambda_m$ of Equation (2.4) at `line 191`.)
- **Discrepancy and compiling counterexample**: Under the linear rescalings (2.4)–(2.5), substituting $z = L\tilde{z}$, $c = c^{\mathrm{ref}}\tilde{c}$, and $\varepsilon_g = \varepsilon_g^{\mathrm{ref}}\tilde{\varepsilon}_g$ already produces one factor of $L c^{\mathrm{ref}} \varepsilon_g^{\mathrm{ref}} = \mu$ (`isDimSolutionLiteral_iff_isContinuousSolution_adimConc`), so retaining $\mu$ inside Equation (2.2) yields attenuation factor $\mu^2$ rather than $\mu$. Theorem `Papers.arxiv_2411_06997.exists_isDimSolution_not_isDimSolutionLiteral` (`Counterexamples.lean`) constructs strictly positive physical scales with $\mu = 2$ and constant positive smooth profiles $w, I_0, \varepsilon_c, \varepsilon_g$ for which the classical dimensional solution `c` satisfies `IsDimSolution` and rescales via `adimConc` to `IsContinuousSolution` with parameter $\mu$, yet fails `IsDimSolutionLiteral`.
- **Formalized statement**: Omitting the premature factor $\mu$ from the dimensional Beer–Lambert exponent (`dimIntensity` and `IsDimSolution` in `DimensionalModel.lean`) gives exact bidirectional equivalence with the dimensionless system (2.6)–(2.7) (`isDimSolution_iff_isContinuousSolution_adimConc` and `isContinuousSolution_iff_isDimSolution_dimConc`).

---

### 2. Sign Hypothesis $\xi w(z_j) \ge 0$ and Zero-Irradiance Accumulator in Theorem 3.1

- **Location**: Section 3, Theorem 3.1 (`Ceseri_Natalini_Pezzella_Preprint.tex:244-246`) and its proof (`lines 247–249`).
- **Source statement**: Theorem 3.1 assumes only that $I(\lambda) \ge 0$ for all $\lambda \in [0, 1]$ and asserts that $\{c_n^j\}_{n \in \mathbb{N}_0}$ in Equation (3.2) is strictly positive and non-increasing with respect to $n$ for every $j$. In the proof (`line 248`), the text further states that $\beta_n^{j,l}$ and $\beta_{n+1}^{j,l}$ are strictly positive and hence $\gamma_{n+1}^j > 0$ for all $n$ and $j$.
- **Discrepancy and compiling counterexamples**:
  1. When $I \equiv 0$ on $[0, 1]$ (which satisfies $I(\lambda) \ge 0$ for all $\lambda \in [0, 1]$ together with strictly positive physical parameters $\xi = 1$, $\mu = 1$ and strictly positive profiles $w \equiv 1$, $\varepsilon_\nu \equiv 1$, $\varepsilon_g \equiv 1$), one has $\beta_n^{j,l} = 0$ and $\gamma_{n+1}^j = 0$, witnessed by `Papers.arxiv_2411_06997.pcGamma_zero_irradiance` and `Papers.arxiv_2411_06997.pcLiteralGamma_zero_irradiance` (`Counterexamples.lean`).
  2. The theorem statement omits the sign hypothesis $\xi w(z_j) \ge 0$; when $\xi w(z_j) < 0$ and $I(\lambda) > 0$, the sequence strictly increases in $n$, witnessed by `Papers.arxiv_2411_06997.exists_not_antitone_pcLiteralSol` (`Counterexamples.lean`).
- **Formalized statement**: Unconditional strict positivity holds for arbitrary real parameters (`pcSol_pos`, `pcLiteralSol_pos`, `predOnlySol_pos` in `PredictorCorrector.lean`). Replacing strict accumulator positivity $\gamma_{n+1}^j > 0$ by nonnegativity $\gamma_{n+1}^j \ge 0$ (`pcGamma_nonneg`) and adding the explicit sign condition $0 \le \xi w(z_j)$ yields time antitonicity for all grid steps (`pcSol_antitone`, `pcLiteralSol_antitone`, `predOnlySol_antitone`).

---

### 3. Degenerate $j = 0$ Surface Boundary Term in Equation (3.2) Breaking Quadratic Convergence

- **Location**: Section 3, Equation (3.2) (`Ceseri_Natalini_Pezzella_Preprint.tex:231-232`) and Theorem 3.2 (`lines 254–260`).
- **Source statement**: In the corrector stages (3.2), the spatial integral $\int_0^{z_j} c(\zeta, t_n)\,d\zeta$ is approximated for all $j = 0, \dots, N_z$ (`line 237`) by
  $$\frac{\Delta z}{2}\left(c_n^0 + 2\sum_{r=1}^{j-1} c_n^r + c_n^j\right),$$
  and Theorem 3.2 claims $\max_{0 \le j \le N_z,\, 0 \le n \le N_t} \lvert c(z_j, t_n) - c_n^j\rvert \le \Theta (\Delta z^2 + \Delta t^2 + \Delta\lambda^2)$.
- **Discrepancy and compiling counterexample**: At the illuminated surface node $j = 0$ ($z_0 = 0$), the exact spatial integral is $\int_0^0 c(\zeta, t_n)\,d\zeta = 0$, whereas the literal expression with empty middle sum $\sum_{r=1}^{-1} c_n^r = 0$ evaluates to $(\Delta z / 2)(c_n^0 + c_n^0) = \Delta z \cdot c_n^0$ (`spatialLiteralSum_zero` in `PredictorCorrector.lean`). This introduces an $\Omega(\Delta z)$ error in the surface optical depth and forces $\lvert c(0, 1) - c_{N_t}^0\rvert = \Omega(\Delta z)$. Theorem `Papers.arxiv_2411_06997.exists_contDiff_not_pcLiteralSol_quadratic_bound` (`Counterexamples.lean`) proves that for strictly positive parameters $\xi = 1$, $\mu = 1$ and constant strictly positive smooth profiles $w \equiv 1$, $I \equiv 1$, $\varepsilon_\nu \equiv 1$, $\varepsilon_g \equiv 1$, no constant $\Theta > 0$ satisfies the quadratic bound of Theorem 3.2 for the literal scheme `pcLiteralSol`.
- **Formalized statement**: Defining the composite spatial trapezoidal sum `spatialTrapSum` to vanish at $j = 0$ (agreeing with `intervalIntegral.compositeTrapezoidal` on $[0, z_j]$ for every $j \ge 1$) produces the repaired scheme `pcSol` (`PredictorCorrector.lean`), which achieves full second-order spatial accuracy (`IsVIESolution.exists_abs_spatial_integral_sub_spatialTrapSum_le` in `Regularity.lean`).

---

### 4. Profile Regularity ($C^2$ vs. $C^1$) Required for Second-Order Convergence in Theorem 3.2

- **Location**: Subsection 3.1, Theorem 3.2 (`Ceseri_Natalini_Pezzella_Preprint.tex:254-260`).
- **Source statement**: Theorem 3.2 assumes only that $I(\lambda)$ is continuously differentiable ($C^1$) on $\Omega = [0, 1]$ (with no regularity assumptions stated on $w, \varepsilon_\nu, \varepsilon_g$) and concludes a global second-order error bound $\Theta(\Delta z^2 + \Delta t^2 + \Delta\lambda^2)$.
- **Discrepancy and compiling counterexamples**: Even for the $j = 0$-repaired scheme `pcSol`, $C^1([0, 1])$ regularity does not suffice for an $O(\Delta\lambda^2)$ composite trapezoidal quadrature error on $[0, 1]$: a $1$-periodic lacunary $C^1$ profile whose Fourier frequencies align with mesh multiples $N_\lambda = 4^m$ exhibits an $\Omega(N_\lambda^{-3/2}) = \Omega(\Delta\lambda^{3/2})$ quadrature residual. In `Counterexamples.lean`:
  1. `Papers.arxiv_2411_06997.exists_contDiff_one_irradiance_not_pcSol_quadratic_bound` constructs a strictly positive profile $I \in C^1([0, 1])$ alongside constant positive smooth profiles $w \equiv 1$, $\varepsilon_\nu \equiv 1$, $\varepsilon_g \equiv 1$ ($\xi = \mu = 1$) for which `pcSol` violates the quadratic error bound along $N_\lambda = 4^m$.
  2. `Papers.arxiv_2411_06997.exists_contDiff_one_absorpG_not_pcSol_quadratic_bound` constructs constant positive smooth $I, w, \varepsilon_\nu$ alongside a strictly positive profile $\varepsilon_g \in C^1([0, 1])$ ($\xi = \mu = 1$) for which `pcSol` likewise violates the quadratic error bound, confirming that second-order regularity is also required on the auxiliary profiles.
- **Formalized statement**: Under $C^2([0, 1])$ regularity on $w, I, \varepsilon_\nu, \varepsilon_g$ (`ContDiffOn ℝ 2 ... (Icc 0 1)`), Theorem `Papers.arxiv_2411_06997.IsContinuousSolution.exists_pcSol_quadratic_error_bound` (`Convergence.lean`) proves the uniform global second-order bound $\max_{j, n} \lvert c(z_j, t_n) - c_n^j\rvert \le \Theta(\Delta z^2 + \Delta t^2 + \Delta\lambda^2)$, while under $C^1([0, 1])$ regularity Theorem `Papers.arxiv_2411_06997.IsContinuousSolution.exists_predOnlySol_linear_error_bound` establishes uniform global first-order convergence $\Theta(\Delta z + \Delta t + \Delta\lambda)$ for the solo predictor `predOnlySol`.

## Source & Attribution

- **Title**: *An Integro-Differential Model of Cadmium Yellow Photodegradation*
- **Author(s)**: Maurizio Ceseri, Roberto Natalini, Mario Pezzella
- **Copyright**: Copyright © 2025 Maurizio Ceseri, Roberto Natalini, Mario Pezzella (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.06997v2 (`arXiv:2411.06997v2`); DOI: https://doi.org/10.1137/24m1709704; *SIAM Journal on Applied Mathematics* 85(6), 2591–2610 (2025).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All continuous and discrete equations, analytical properties, parameter identities, observables, and theorems in Sections 1–5 of `Ceseri_Natalini_Pezzella_Preprint.tex` are formalized in `namespace Papers.arxiv_2411_06997`, including the global second-order convergence proof omitted as technical in Subsection 3.1 (`Ceseri_Natalini_Pezzella_Preprint.tex:252-260`). Empirical figure curves and floating-point simulation tables in Sections 3–5 are not re-generated as numerical arrays; their underlying analytical definitions, parameter bounds, and monotonicity properties are proved symbolically.
- **Formalization notes and statement repairs**: Four statement discrepancies in Sections 2 and 3 are documented with compiling counterexamples in `## Formalization Notes` and `Papers/arxiv_2411_06997/Counterexamples.lean`, alongside their amended theorems.

## Module Map

| Module | Contents |
|:--- |:--- |
| `PaperLib/NumericalAnalysis/Quadrature/LeftEndpoint.lean` | Reusable composite left-endpoint Riemann quadrature (`Quadrature.compositeLeftEndpointSum`), Peano-kernel identity, first-order $O((b-a)^2/n)$ error bounds, and Lipschitz stability on `[a, b]`. |
| `Papers/arxiv_2411_06997/DimensionalModel.lean` | Section 1–2 physical constants (`photonEnergy`, CdS cutoff wavelength bounds), Eilers–Peeters function `eilersPeeters` and right inverse `eilersPeetersInv`, mass-conserving PDS `IsPDSSolution`, Beer–Lambert dimensional model `IsDimSolution` (and literal variant `IsDimSolutionLiteral`), rescaling operators, and bidirectional equivalence `isDimSolution_iff_isContinuousSolution_adimConc`. |
| `Papers/arxiv_2411_06997/ContinuousModel.lean` | Dimensionless PDE `IsContinuousSolution`, implicit Volterra integral equation `IsVIESolution`, equivalence `isContinuousSolution_iff_isVIESolution`, strict positivity, exponential a priori bounds, and time antitonicity. |
| `Papers/arxiv_2411_06997/WellPosedness.lean` | Contraction-based Picard iteration `picardIter`, global existence and uniqueness of `continuousSol` (`isContinuousSolution_continuousSol`, `IsContinuousSolution.eq_on_Icc`), vanishing-humidity decoupling (`barrierConc`), and parameter comparison theorems (`anti_xi`, `anti_water`, `mono_mu`, `mono_absorpDiff`). |
| `Papers/arxiv_2411_06997/PredictorCorrector.lean` | Uniform grid `meshStep`/`meshNode`, explicit Predictor–Corrector discretization `pcSol` (repaired $j = 0$ spatial trapezoidal sum), literal scheme `pcLiteralSol`, solo predictor `predOnlySol`, unconditional strict positivity, and time antitonicity (`pcSol_antitone`, `pcLiteralSol_antitone`, `predOnlySol_antitone`). |
| `Papers/arxiv_2411_06997/Regularity.lean` | Interior $C^2$ temporal and spatial regularity of Volterra solutions (`IsVIESolution.contDiffOn_time`, `IsVIESolution.contDiffOn_space`) and uniform single-panel/composite trapezoidal and left-endpoint quadrature error bounds. |
| `Papers/arxiv_2411_06997/ExperimentsAndSensitivity.lean` | Subsection 3.1 benchmark problem (`isContinuousSolution_toy`), discrete $L^1$ error `meanSpaceTimeError` and `expOrderOfConvergence`, reflectance-to-absorptivity transform `absorpFromReflectance`, Base Case Test parameter checks (`bctNu_eq`, `bctMu_bounds`, `bctXi_cm_bounds`), `separationFront` and `logSeparationFit`, APT/UVT/WPT observables (`IsVIESolution.mono_absorpG`, `discreteCumulativeConc`, `continuousCumulativeConc`), and Section 5 sensitivity observable `continuousRelOverallConc` with OAT monotonicity. |
| `Papers/arxiv_2411_06997/Convergence.lean` | Global $L^\infty$ and $L^1$ discretization error metrics, first-order convergence of `predOnlySol` for $C^1$ data (`IsContinuousSolution.exists_predOnlySol_linear_error_bound`), repaired second-order convergence of `pcSol` for $C^2$ data (`IsContinuousSolution.exists_pcSol_quadratic_error_bound`), dyadic reference-grid error bound, toy-problem specializations, and non-local spatial variation under uniform data (`const_water_spatial_variation`). |
| `Papers/arxiv_2411_06997/Counterexamples.lean` | Compiling counterexamples on genuine analytical carriers establishing all four items in `## Formalization Notes`. |
| `Papers/arxiv_2411_06997.lean` | Top-level umbrella re-exporting all eight paper modules. |
