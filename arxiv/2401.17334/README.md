# Formalization of Medovikov, Panchenko, and Prokhorov (`arXiv:2401.17334v1`)

Formalization in Lean 4 of the theoretical model, Bernstein–Kantorovich copula sieve,
semiparametric efficient score / Riesz representer calculus, asymptotic normality (Theorem 1),
semiparametric efficiency bound (Theorem 2), and intended-domain non-vacuity witnesses from
`arXiv:2401.17334v1` (`sieve_v2.tex`), verified **under standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no custom
axioms or external megatheorems.

## Formalization Notes

All notes below refer strictly to the compiled text of `sieve_v2.tex`
(`arXiv:2401.17334v1`, lines 1–1404 up to `\end{document}`, excluding `%`-commented draft blocks).

### 1. Codomain `[0, 1]` in the Definition of the Copula Density Space `Γ`

- **Source location**: `sieve_v2.tex`, Section 2, lines 195–196.
- **Note**: The compiled definition of the nonparametric copula density parameter space
  writes
  `Γ = {c(u) : [0, 1]^m → [0, 1], ∫_{[0,1]^m} c(u) du = 1, ∫_{[0,1]^{m-1}} c(u) du_{-ℓ} = 1, ∀ ℓ}`.
  Restricting the codomain of a probability density `c` on `[0, 1]^m` to `[0, 1]` forces `c ≤ 1`
  everywhere on `[0, 1]^m`. Since `∫_{[0,1]^m} (1 - c(u)) du = 0` and `1 - c ≥ 0` a.e., this
  forces `c = 1` almost everywhere on `[0, 1]^m` (collapsing `Γ` to the independence copula). It
  also excludes standard copula densities used later in the paper, such as the bivariate
  Farlie–Gumbel–Morgenstern (FGM) copula density with `θ = 1 / 2` (attaining `3 / 2 > 1` at
  `(0, 0)`) and the `J = 2` Bernstein–Kantorovich sieve density `c_{J_N}` (which can attain values
  up to `J_N^m`, whereas the sieve weights `ω_v` satisfy `0 ≤ ω_v ≤ 1` on lines 242–243).
- **Counterexample and formalization**:
  - `Papers.arxiv_2401_17334.erratum1_codomain_unitInterval_collapses`
    (`Papers/arxiv_2401_17334/SourceErrata.lean`) proves that any copula density taking values in
    `[0, 1]` on `[0, 1]^m` equals `1` a.e. (`unitCubeMeasure`-a.e.) and induces the independence
    copula measure.
  - `Papers.arxiv_2401_17334.erratum1_fgm_half_violates_unitInterval` and
    `Papers.arxiv_2401_17334.erratum1_bernstein_violates_unitInterval` exhibit genuine copula
    densities (`fgmHalfCopula` and the `J = 2` FGM Bernstein–Kantorovich density) attaining
    `3 / 2 ∉ [0, 1]` at `0 ∈ [0, 1]^2`.
  - **Formalization**: Model `Γ` using `ProbabilityTheory.IsMultivariateCopulaDensity m c` (requiring
    `0 ≤ᵐ[unitCubeMeasure (Fin m)] c` with no upper bound `≤ 1`), matching lines 226–227 ("non-negative
    functions that integrate to one and have uniform marginals") and Eq. (2).

### 2. Scalar Zero-Mean Constraint vs. Marginal-Slice Tangent Constraint in Eqs. (4), (6), and (8)

- **Source location**: `sieve_v2.tex`, Section 2.2 (*Asymptotic
  Properties*), lines 407, 427, and 528 (accompanying Eqs. (4), (6), and (8)).
- **Note**: In the componentwise nuisance variance minimization problem
  Eq. (4) (lines 398–407), the efficient score definition Eq. (6)
  (lines 417–429), and the plug-in variance estimator Eq. (8) (lines 521–528), the
  compiled text specifies the side constraint on nuisance directions `g_q` as a scalar global
  expectation `E[c(u)⁻¹ g_q(u)] = 0` (lines 407, 427) or `∫ g_q(u) / ĉ(u) du = 0` (line 528).
  However, a tangent direction `g_q` to the space of copula densities along paths `c + t g_q` must
  preserve every one-dimensional uniform marginal constraint `∫_{[0,1]^{m-1}} (c + t g_q) du_{-ℓ} = 1`
  for a.e. `u_ℓ ∈ [0, 1]`, which requires vanishing of all `(m - 1)`-dimensional coordinate slice
  integrals:
  `∫_{[0,1]^{m-1}} g_q(ins_ℓ(t, w)) dw = 0` for all `ℓ ∈ Fin m` and a.e. `t ∈ [0, 1]`.
  If only the global scalar integral `E[c⁻¹ g_q] = 0` (or `∫ g_q / c du = 0`) is enforced, then
  mean-zero univariate functions of a single uniform coordinate such as `g(u) = -Φ⁻¹(u₀)` remain
  admissible even though they violate the marginal-slice constraints. On the bivariate Gaussian
  location model at independence (`c₀ ≡ 1`, `β₀ = 0`, where `AssumptionA1`–`AssumptionA4` hold
  and the true efficient Fisher information matrix is the identity `1`), this perturbation satisfies
  `copulaScoreFun = -componentScoreFun 0` a.e. and collapses the variance infimum in Eq. (4)
  from `1` to `0`.
- **Counterexample and formalization**:
  - `Papers.arxiv_2401_17334.erratum2_scalar_zero_mean_collapses_variance_to_zero`
    (`Papers/arxiv_2401_17334/SourceErrata.lean`) proves on the verified Gaussian location +
    independence witness (`gaussLocPDF`, `c₀ = 1`) that `g(u) = -(gaussianReal 0 1).quantile (u 0)`
    satisfies both `∫ u, (c₀ u)⁻¹ * g u ∂hci.measure = 0` and
    `∫ u, g u / c₀ u ∂unitCubeMeasure (Fin 2) = 0`, violates `IsCopulaTangentDensity 2 g`, makes
    the Eq. (4) objective equal `0`, and drives `sInf S_scalar = 0` while `sInf S_tan = 1`.
  - **Formalization**: Formalize the copula nuisance tangent space via `IsCopulaTangentDensity`
    (`Papers/arxiv_2401_17334/Model.lean`) requiring zero `(m - 1)`-dimensional slice integrals
    along every coordinate `ℓ : Fin m`, under which `sInf_copulaTangentDensity_variance_eq`
    (`Papers/arxiv_2401_17334/RieszEfficiency.lean`) matches `efficientFisherInfo`.

## Source & Attribution

- **Title**: *Efficient estimation of parameters in marginals in semiparametric multivariate models*
- **Author(s)**: Ivan Medovikov, Valentyn Panchenko, Artem Prokhorov
- **Copyright**: Copyright © 2024 Ivan Medovikov, Valentyn Panchenko, Artem Prokhorov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.17334 (`arXiv:2401.17334v1`); arXiv econ.GN (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Coverage

This formalization covers all mathematical definitions, assumptions, constructions, and theorems
in the compiled source `sieve_v2.tex` (`arXiv:2401.17334v1`,
Sections 1–2):

- **Semiparametric copula model and regularity assumptions (Sections 1 and 2.2)**:
  - Sklar's joint density decomposition (Eq. (1)), marginal
    measures/CDFs, probability integral transform (`cdfTransform`), and empirical log-likelihood
    (`empLogLik`).
  - Copula density space (`copulaDensitySpace`), semiparametric statistical model
    (`copulaModel`), interior Hölder log-copula densities (`IsHolderLogCopulaDensity`), directional
    score calculus (`hasFDerivAt_logJointPDF_wrt_beta`, `hasDerivAt_logJointPDF_path`), Fisher
    inner product and Hilbert tangent spaces (`copulaNuisanceSpace`, `fisherTangentSpace`), and
    Assumptions A1–A4 (`AssumptionA1`–`AssumptionA4`).
- **Independence / QMLE and Bernstein–Kantorovich sieve (Sections 1 and 2.1)**:
  - Reduction of Sklar likelihood, scores, and empirical log-likelihood under the independence
    copula (`jointPDF_indep`, `empLogLik_indep`).
  - Bernstein–Kantorovich copula sieve (`bernsteinSieveSpace`, Eq. (2)), membership of independence and bivariate FGM
    densities, convexity, automatic copula validity without normalization, interior Hölder
    regularity (`isHolderLogCopulaDensity_bernsteinKantorovichPDF`), histogram cells and empirical
    weights (`bernsteinHistCell`, `empiricalCopulaHistWeights`, Eq. (3)), and
    uniform density convergence on `[0, 1]^m` (`exists_bernsteinSieveSpace_tendstoUniformlyOn`).
- **Nuisance variance problem, Riesz representer, and efficient information (Section 2.2)**:
  - Linear parameter functionals (`linearParamFunctional`), efficient score vector and efficient
    Fisher information matrix (`efficientScoreVec`, `efficientFisherInfo`, Eq. (6)), orthogonal Hilbert-projection characterization of the nuisance variance
    problem (`sInf_copulaTangentDensity_variance_eq`, Eq. (4)),
    explicit Riesz representer (`rieszScoreRep_eq_combinedScoreLp`, Eq. (7)), equivalence between Assumption A3 and boundedness of all linear
    functionals (`forall_linearParamFunctional_bdd_iff_assumptionA3`), supremum identity (Eq. (5)), and positive semidefinite plug-in variance estimators (Eq. (8)).
- **Asymptotic normality and semiparametric efficiency (Section 2.2, Theorems 1 and 2)**:
  - **Theorem 1 (Consistency and Asymptotic Normality)**: vector efficient influence function
    (`efficientInfluenceFun`), asymptotic linearity (`tendsto_measureReal_norm_smul_sub_eq_sum_efficientInfluenceFun`),
    consistency in probability (`tendsto_measureReal_norm_sub_ge_betaHat`), and convergence in
    distribution of `√N (βHat - β₀)` to `N(0, (E[S_β S_β'])⁻¹)`
    (`tendstoInDistribution_sqrt_mul_sub`, `tendstoInDistribution_sqrt_mul_linearParamFunctional_sub`).
  - **Theorem 2 (Semiparametric Efficiency Bound)**: Severini–Tripathi parametric submodel bound and supremum
    (`semiparametric_efficiency_bound_submodel`), directional variance and Loewner lower bound for
    unbiased linear influence functions (`semiparametric_efficiency_bound_linear_estimators`),
    exact efficiency attainment by the sieve MLE (`smle_attains_semiparametric_efficiency_bound`),
    and Hájek–Le Cam LAN convolution lower bounds (`hajek_submodel_lower_bound_1d`,
    `hajek_lower_bound_on_submodel`).
- **Non-vacuity witnesses and source discrepancy counterexamples**:
  - Concrete intended-domain witness satisfying `AssumptionA1 ∧ AssumptionA2 ∧ AssumptionA3 ∧
    AssumptionA4` jointly (`gaussLoc_indep_satisfies_A1_to_A4`, bivariate unit-variance Gaussian
    location marginals with independence copula and sample mean).
  - Non-trivial dependent witness (`fgmHalfCopula`, `θ = 1 / 2`) satisfying `AssumptionA1 ∧
    AssumptionA2 ∧ AssumptionA3` jointly (`gaussLoc_fgm_satisfies_A1_to_A3`).
  - Compiling counterexamples and adjusted formulations for two source statement discrepancies documented in
    `## Formalization Notes`.

### Boundary Notes and Out-of-Scope Material

- **Empirical/simulation sections and external supplement**: Section 3 (Monte Carlo simulation
  tables and asymptotic relative efficiency plots for exponential, Gaussian, Plackett, Frank, and
  Clayton copulas), Section 4 (empirical Portfolio Value-at-Risk case study for Bank of America
  stock), Sections 5–6 (concluding remarks and links to external Matlab code/data), and external
  supplementary appendices (`Appendix A–F`, which are referenced in text but not included in the
  compiled LaTeX source; commented draft lines in `sieve_v2.tex` are excluded) are out of scope.
- **High-level rate conditions in Assumption A4**: As in the paper itself, `AssumptionA4` packages
  the convergence rate `‖θHat - θ₀‖ = O_P(δ_N)` and quadratic likelihood expansion. While we
  verify `AssumptionA1 ∧ AssumptionA2 ∧ AssumptionA3 ∧ AssumptionA4` jointly on the Gaussian
  location + independence witness and verify uniform density approximation and interior Hölder
  regularity for `bernsteinSieveSpace`, proving a general nonparametric sieve MLE rate theorem
  for growing Bernstein–Kantorovich sieves (`J_N → ∞`) is left as a separate empirical-process
  development.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2401_17334` (`Papers/arxiv_2401_17334.lean`) | Umbrella module re-exporting all formalization leaves |
| `Papers.arxiv_2401_17334.Model` | Eq. (1), Sklar joint model, Assumptions A1–A4, score calculus, Fisher space |
| `Papers.arxiv_2401_17334.BernsteinSieve` | Independence/QMLE specialization, Eqs. (2)–(3), Hölder regularity, uniform sieve convergence |
| `Papers.arxiv_2401_17334.RieszEfficiency` | Eqs. (4)–(8), efficient score/information, Riesz representer, A3 equivalence, plug-in covariance |
| `Papers.arxiv_2401_17334.Asymptotics` | Efficient influence function, asymptotic linearity, Theorem 1 (CAN), consistency |
| `Papers.arxiv_2401_17334.EfficiencyBound` | Theorem 2 (semiparametric efficiency bound): Severini–Tripathi, linear estimator, attainment, and LAN bounds |
| `Papers.arxiv_2401_17334.GaussianWitnessBase` | Bivariate Gaussian location family, `boundedHolderCopulaSpace`, shared A1/A2 lemmas |
| `Papers.arxiv_2401_17334.GaussianIndepWitness` | Joint intended-domain A1–A4 witness (`gaussLoc_indep_satisfies_A1_to_A4`) |
| `Papers.arxiv_2401_17334.GaussianFgmWitness` | Dependent FGM (`θ = 1 / 2`) joint A1–A3 witness (`gaussLoc_fgm_satisfies_A1_to_A3`) |
| `Papers.arxiv_2401_17334.SourceErrata` | Compiling disproofs and adjusted formulations for the two discrepancies in `## Formalization Notes` |

Shared paper-independent multivariate copula density and Bernstein–Kantorovich sieve theory is
housed in `PaperLib.Probability.Copula.Multivariate.Density` and
`PaperLib.Probability.Copula.Multivariate.BernsteinKantorovich`.
