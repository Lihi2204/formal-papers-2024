# Travelling Wave Solutions of an Equation of Harry Dym Type Arising in the Black–Scholes Framework

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Zubelli, Singh, Albani, and Kourakis, *Travelling wave solutions of an equation of Harry Dym type arising in the Black-Scholes framework* (`arXiv:2412.19020v2`, compiled source `ZSAK2024_v2_arxiv.tex`).

## Formalization Notes

Reference source: Jorge P. Zubelli, Kuldeep Singh, Vinicius Albani, and Ioannis Kourakis, *Travelling wave solutions of an equation of Harry Dym type arising in the Black-Scholes framework*, `arXiv:2412.19020v2` (`ZSAK2024_v2_arxiv.tex`).

### 1. Monotonicity of Soliton Width and Amplitude in $\Lambda$ (Section 4, lines 289–292)

#### Source statement (`arXiv:2412.19020v2`, `ZSAK2024_v2_arxiv.tex`, line 292)

After setting $v_0 = 1$ with existence window $\Lambda \in (0, 1)$ and discussing the numerically integrated dark-soliton profiles in Fig. 1, the text states:

> *"It is evident in all figures that the soliton width decreases while its maximum amplitude increased, as $\Lambda$ increases."*

#### Note

For any positive equilibrium background $v_0 > 0$ and wave speed $\Lambda \in (0, v_0^3)$, the travelling-wave energy balance `(e6)`–`(e7)` has a unique (up to spatial translation) non-constant positive localized solution (`Papers.arxiv_2412_19020.eq_shift_fhdSoliton_of_localized`), namely the smooth dark soliton (`Papers.arxiv_2412_19020.fhdSoliton`):
$$
u(\xi) = \frac{\Lambda / v_0^2}{1 - (1 - \Lambda / v_0^3)\tanh^2 s(\xi)}, \qquad
\xi(s) = \frac{2}{\sqrt{1 - \Lambda/v_0^3}}\,s - 2\,\mathrm{artanh}\!\left(\sqrt{1 - \Lambda/v_0^3}\tanh s\right),
$$
taking values in $[\Lambda / v_0^2, v_0)$ with unique trough $u(0) = \Lambda / v_0^2 < v_0$ and $\lim_{\xi \to \pm\infty} u(\xi) = v_0$. Consequently, as $\Lambda$ increases across $(0, v_0^3)$:

1. **Dip amplitude decreases**: the maximum excursion from equilibrium $v_0$,
   $$
   A(v_0, \Lambda) = v_0 - u(0) = v_0 - \frac{\Lambda}{v_0^2},
   $$
   is **strictly decreasing** in $\Lambda$ (note that while the trough value $u(0) = \Lambda / v_0^2$ itself moves upward toward $v_0$, the soliton amplitude $v_0 - u(0)$ shrinks monotonically).
2. **Spatial decay length and width increase**: both the asymptotic exponential decay length
   $$
   L(v_0, \Lambda) = \frac{1}{\sqrt{1 - \Lambda / v_0^3}}
   $$
   and the half-width $\xi_\theta(v_0, \Lambda)$ solving $u(\xi_\theta) = \Lambda/v_0^2 + \theta\,(v_0 - \Lambda/v_0^2)$ at any fixed relative recovery depth $\theta \in (0, 1)$ (in particular the full width at half-depth $\theta = 1/2$) are **strictly increasing** in $\Lambda$.

#### Lean counterexample and amended theorems (`Papers/arxiv-2412.19020/SolitonSolutions.lean`)

* **Counterexample (`Papers.arxiv_2412_19020.line292_erratum_counterexample`)**: for $v_0 = 1$ (matching Fig. 1) and $\Lambda_1 = 1/4 < 3/4 = \Lambda_2$ in $(0, 1)$, both `fhdSoliton 1 (1/4)` and `fhdSoliton 1 (3/4)` are non-constant, strictly positive, localized solutions of the Financial Harry Dym travelling-wave ODE with $v_0 = 1$, yet:
  * `solitonAmplitude 1 (3 / 4) < solitonAmplitude 1 (1 / 4)` ($1/4 < 3/4$),
  * `solitonDecayLength 1 (1 / 4) < solitonDecayLength 1 (3 / 4)` ($2/\sqrt{3} < 2$),
  * `solitonHalfWidth 1 (1 / 4) (1 / 2) < solitonHalfWidth 1 (3 / 4) (1 / 2)`.
* **Sharp monotonicity theorems**:
  * `Papers.arxiv_2412_19020.strictAntiOn_solitonAmplitude`: for $v_0 > 0$, $\Lambda \mapsto v_0 - \Lambda / v_0^2$ is strictly decreasing on $(0, v_0^3)$.
  * `Papers.arxiv_2412_19020.strictMonoOn_solitonDecayLength`: for $v_0 > 0$, $\Lambda \mapsto (1 - \Lambda / v_0^3)^{-1/2}$ is strictly increasing on $(0, v_0^3)$.
  * `Papers.arxiv_2412_19020.strictMonoOn_solitonHalfWidth` and `Papers.arxiv_2412_19020.strictMonoOn_two_mul_solitonHalfWidth`: for $v_0 > 0$ and $\theta \in (0, 1)$, both the half-width and full width $2\xi_\theta$ are strictly increasing on $(0, v_0^3)$ (proved via the positive derivative formula `hasDerivAt_unitHalfWidth`).

## Source & Attribution

- **Title**: *Travelling wave solutions of an equation of Harry Dym type arising in the Black-Scholes framework*
- **Author(s)**: Jorge P. Zubelli, Kuldeep Singh, Vinicius Albani, Ioannis Kourakis
- **Copyright**: Copyright © 2025 Jorge P. Zubelli, Kuldeep Singh, Vinicius Albani, Ioannis Kourakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.19020 (`arXiv:2412.19020`, `arXiv:2412.19020v2`, `ZSAK2024_v2_arxiv.tex`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms:
  - **Section 1**: The local-volatility Black–Scholes operator, classical PDE solution predicates (`BS0`, `BS1`), exact transformation to the discounted forward-log-price PDE (`BS2`), and concrete non-vacuity instantiations using the closed-form Black–Scholes European call price from `TauCeti.Probability.Finance.BlackScholes`.
  - **Section 3**: The isospectral second-order ODE `ψ_xx - ψ_x = -(λ / v^2) ψ` (`der1`), companion `2×2` linear system (`der2`), time-deformation compatibility (`der3`–`der4`), coupled zero-curvature system (`der5`–`der5d`), automatic trace conservation `(A + D)_x = 0` (`der6a`), trace-free AKNS reduction (`der6b`–`der7`), and derivation of the Financial Harry Dym (FHD) equation `v_t = v^3 (v_xxx - v_x)` (`der8`, `e1`) in the soliton gauge `B = -4 λ v` (built on the reusable zero-curvature PDE library `PaperLib.Analysis.PDE.ZeroCurvature`).
  - **Section 4**: Travelling-wave coordinate reduction `ξ = x - Λ t`, first and second integrations (`e3`–`e5`), energy balance and Sagdeev pseudopotential `S(v)` (`e6`–`e7`), sharp soliton existence window `Λ ∈ (0, v₀^3)` (including `(0, 1)` when `v₀ = 1`), explicit `C^∞` dark-soliton profiles `fhdSoliton` and `fhdSolitonWave`, translation uniqueness via two-sided Grönwall comparison, and exact parameter monotonicity for amplitude, decay length, and half-width (alongside a counterexample and repair for the monotonicity remark at line 292; see `## Formalization Notes`).
  - **Section 5 (mathematical identity only)**: The log-moneyness coordinate equivalence `x = log(F / K) ↔ F = K exp(x)` (`logMoneyness_iff`).
- **Outside the formalization scope**: External plot files (`Fig1`–`Fig7`) and empirical Henry Hub natural gas / WTI crude oil option datasets referenced in Section 5 (`ZSAK2024_v2_arxiv.tex`, lines 281–323) are not included in the source archive and are not formalized.

## Module Structure & Source Mapping

| Module | Compiled Source Coverage (`ZSAK2024_v2_arxiv.tex`) | Key Declarations (`Papers.arxiv_2412_19020`) |
|:--- |:--- |:--- |
| `BlackScholesOperator.lean` | Section 1 (`BS0`–`BS2`, lines 88–122); Section 5 (`log`-moneyness, line 307) | `bsSpatialOp`, `IsBlackScholesSolAt`, `IsBlackScholesSol`, `logPriceOp`, `IsReducedLogPriceSolAt`, `isBlackScholesSolAt_iff_isReducedLogPriceSolAt`, `isBlackScholesSol_callValue`, `logMoneyness_iff` |
| `ZeroCurvatureFHD.lean` | Section 3 (`der1`–`der8`, lines 151–222); Section 4 (`e1`, lines 230–235) | `IsSpectralODE`, `fhdMatrixM`, `isSpectralODE_iff_fhdMatrixM`, `fhdMatrixN`, `isZeroCurvatureAt_fhd_iff_system`, `fhdTraceFreeMatrixN`, `fhd_evolution_of_isZeroCurvatureAt`, `IsFinancialHarryDymAt`, `IsFinancialHarryDymSol`, `fhdSolitonGaugeN`, `isZeroCurvatureAt_fhdSolitonGaugeN_iff`, `isFinancialHarryDymSol_travellingWave_iff` |
| `SagdeevPotential.lean` | Section 4 (`der8`, `e1`–`e7`, equilibrium conditions, lines 221–278) | `IsFhdTravellingWaveODE`, `IsFhdTravellingWaveDivODE`, `IsLocalizedProfile`, `sagdeevPotential`, `firstIntegral_of_isFhdTravellingWaveDivODE`, `secondOrderODE_of_isLocalizedProfile`, `secondIntegral_of_secondOrderODE`, `energyBalance_of_isFhdTravellingWaveDivODE`, `not_exists_localized_pos_soliton_of_outside_Ioo` |
| `SolitonSolutions.lean` | Section 4 (explicit soliton, uniqueness, qualitative `Λ`-dependence, lines 264–292) | `solitonCoord`, `solitonParam`, `unitFhdSoliton`, `fhdSoliton`, `exists_localized_pos_soliton_iff`, `eq_shift_fhdSoliton_of_localized`, `solitonAmplitude`, `solitonDecayLength`, `solitonHalfWidth`, `strictAntiOn_solitonAmplitude`, `strictMonoOn_solitonDecayLength`, `strictMonoOn_solitonHalfWidth`, `line292_erratum_counterexample` |
| `MainResults.lean` | Integrated Sections 1, 3, and 4 | `fhdSolitonWave`, `isFinancialHarryDymSol_fhdSolitonWave`, `isZeroCurvatureAt_fhdSolitonWave`, `exists_localizedPositiveSolitonWave_iff`, `eq_shift_fhdSolitonWave_of_localized`, `solitonLocalVol`, `blackScholes_fhdSoliton_bridge`, `blackScholes_fhdSoliton_bridge_spot_witness` |
| `../arxiv-2412.19020.lean` | Umbrella export | Re-exports all five paper modules |

Reusable zero-curvature PDE and `2×2` AKNS theory developed alongside this formalization lives in `PaperLib.Analysis.PDE.ZeroCurvature` (`Matrix.entrywiseDeriv`, `Matrix.IsZeroCurvatureAt`, Schwarz fundamental-matrix compatibility, scalar trace gauge invariance, `Matrix.driftedSLMatrix`, `Matrix.aknsTraceFree`, `Matrix.akns_evolution_of_isZeroCurvatureAt`).

## Verification

- Build: `lake build`
- Linter: `lake exe runLinter --no-build`
- Axioms: `lake exe axioms --module 'Papers.arxiv_2412_19020'` (standard axioms only: `propext`, `Classical.choice`, `Quot.sound`)
