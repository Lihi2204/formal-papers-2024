# Formalization of *A Practical Approach to Causal Inference over Time* (`arXiv:2410.10502v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical results in Martina Cinquini, Isacco Beretta, Salvatore
Ruggieri, and Isabel Valera, *A Practical Approach to Causal Inference over Time*
(`arXiv:2410.10502v1`). All declarations reside in `namespace Papers.arxiv_2410_10502` and are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below concern the compiled LaTeX source of Martina Cinquini, Isacco Beretta,
Salvatore Ruggieri, and Isabel Valera, *A Practical Approach to Causal Inference over Time*,
`arXiv:2410.10502v1`. Counterexamples are formalized in [`Errata.lean`](Papers/arxiv_2410_10502/Errata.lean) and sharp
amended statements appear in the corresponding development modules.

### 1. VAR Causal Graph Matrix-Index Orientation (`Sections/02-preliminaries.tex`, line 167)

- **Source statement (`arXiv:2410.10502v1`, `Sections/02-preliminaries.tex:167`)**:
  For the `VAR(p)` equation `X_t = ν + A_1 X_{t-1} + ... + A_p X_{t-p} + u_t` (Section 2.3, line 121),
  Section 2.3 states:
  > An edge `(V_i, V_j)` is present iff `∃ k. A_k[i, j] ≠ 0`.
- **Note**: In the paper's general difference-equation graph definition (`Sections/02-preliminaries.tex:104`), a directed edge `(V_i, V_j)` is present iff `∃ k > 0` such that `∂_{X_t^{(i)}} X_{t+k}^{(j)} ≠ 0`. Under left matrix multiplication `(A_k X_{t-k})_j = ∑_i A_k[j, i] X_{t-k}^{(i)}`, component `X_{t-k}^{(i)}` influences `X_t^{(j)}` through `A_k[j, i]` rather than `A_k[i, j]` (which agrees with the paper's inverted pendulum graph in Figure 2a / Figure 5, where `A_1[1, 0] = √2 / 2` labels edge `X^{(1)} → X^{(2)}`).
- **Counterexample (`Errata.lean`)**: `erratumIndexVAR` (`A_1 = !![0, 0; 1, 0]` on `Fin 2`) and `erratumIndexVAR_counterexample` show that `erratumIndexVAR` is stable and its difference-equation graph `erratumIndexVAR.toFinSDE.causalGraph` has edge `0 → 1` (and not `1 → 0`), while `A_1[0, 1] = 0` and `A_1[1, 0] = 1 ≠ 0`.
- **Formalization repair (`Defs.lean`)**: `VectorAR.causalGraph` defines adjacency `i → j` as `∃ k, V.lag k j i ≠ 0`, making `VectorAR.toFinSDE_causalGraph_eq` exact.

### 2. VAR-to-SCM Graph Equality Under Lag Cancellation (`Sections/04-interventions.tex`, line 27)

- **Source statement (`arXiv:2410.10502v1`, `Sections/04-interventions.tex:27`, Theorem 1, Item 1)**:
  > `D` and `M` share the same causal graph, i.e., `G_M = G_D`.
- **Note**: The associated linear SCM matrix is `Ã = ∑_{k=1}^p A_k`. When `p ≥ 2`, non-zero entries `A_k[j, i]` at individual lags can cancel in the sum `∑_k A_k[j, i] = 0`, removing edges present in `G_D` from `G_M`. Thus `G_M ⊆ G_D` holds unconditionally, whereas equality requires non-cancellation of lag sums.
- **Counterexample (`Errata.lean`)**: `erratumCancelVAR` (`A_1 = !![0, 0; 1, 0]`, `A_2 = !![0, 0; -1, 0]` on `Fin 2`) and `erratumCancelVAR_counterexample` prove that `erratumCancelVAR` is stable and has edge `0 → 1` in `erratumCancelVAR.causalGraph`, while `0 → 1` is absent in `erratumCancelVAR.varSCM.toCausalEquations.causalGraph`, so `G_M ≠ G_D`.
- **Formalization repair (`Equivalence.lean`)**: `varSCM_causalGraph_le` proves `G_M ≤ G_D` unconditionally, and `varSCM_causalGraph_eq_of_no_cancel` proves `G_M = G_D` under the explicit non-cancellation hypothesis `(∃ k, V.lag k j i ≠ 0) → (∑ k, V.lag k j i) ≠ 0`.

### 3. Scalar Linear RDE Equilibration Coefficient Condition (`appendices/A-difference-equations.tex`, line 78)

- **Source statement (`arXiv:2410.10502v1`, `appendices/A-difference-equations.tex:78`, Example 2)**:
  For the first-order scalar linear RDE `X_t = a(ω) X_{t-1} + b(ω)` introduced in Example 1 (`appendices/A-difference-equations.tex:44`), Example 2 (RDE equilibration, line 78) states:
  > Assuming `a(ω) < 1 ∀ ω ∈ Ω`, `X_t →^{a.s.} X_∞ = b(Ω) ∑_{i=0}^∞ a(Ω)^i = b(Ω) / (1 - a(Ω))`.
- **Note**: Values `a(ω) ≤ -1` satisfy `a(ω) < 1`, yet the geometric series `∑_{i=0}^∞ a(ω)^i` diverges and `X_t(ω)` does not converge whenever `X_0(ω) ≠ b(ω) / (1 - a(ω))`.
- **Counterexample (`Errata.lean`)**: `erratumNegCoeffRDE` (`a ≡ -2`, `b ≡ 0`, `X_0 ≡ 1`) and `erratumNegCoeffRDE_diverges` show that `∀ ω, a ω < 1` holds while `erratumNegCoeffRDE` has no almost-sure limit under `Measure.dirac ()`.
- **Formalization repair (`Equilibration.lean`)**: `tendsto_scalarLinearRDE_of_abs_lt_one` and `stronglyEquilibrates_scalarLinearRDE_of_abs_lt_one` prove almost-sure convergence and strong equilibration to `b ω / (1 - a ω)` under the sharp condition `∀ᵐ ω ∂P, |a ω| < 1`.

### 4. Lower-Triangular Forcing Stability Beyond Lag Order `p = 2` (`appendices/B-svar-properties.tex`, line 212)

- **Source statement (`arXiv:2410.10502v1`, `appendices/B-svar-properties.tex:212`, Section B.2)**:
  The paragraph *Stable VARs with at most self-loops are interventionally stable* asserts that whenever all lag matrices `A_k` of a stable `VAR(p)` model are (non-strictly) lower triangular, the intervened model under any forcing intervention `F ≥ 0` remains stable. Its argument states that each diagonal factor `p_i(z) = 1 - ∑_{k=1}^p A_k[i, i] z^k` satisfies `p_i(z) > 0` for `|z| < |z_{min}|`, and hence `p_i(z) + F > F > 0` for `|z| ≤ 1`.
- **Note**: For complex `z` in the closed unit disk `‖z‖ ≤ 1`, `p_i(z)` is complex-valued rather than positive real, so `p_i(z) ≠ 0` on `‖z‖ ≤ 1` does not prevent `p_i(z) + F = 0` at a complex point `z` with `‖z‖ ≤ 1` once `p ≥ 3`. (By contrast, the strictly lower-triangular / acyclic case preserves stability for all `p`.)
- **Counterexample (`Errata.lean`)**: `erratumCubicVAR` (1-dimensional `VAR(3)` with `det A(z) = (1 - (9 / 10) z)^3`) and `erratumCubicForcing` (`F = 1 / 8`) satisfy `erratumCubicVAR_counterexample`: `erratumCubicVAR` is lower-triangular and stable, yet `(erratumCubicForcing.toIntervenedVAR erratumCubicVAR).IsStable` fails because `z₀ = 5 / 6 + (5 √3 / 18) i` (`‖z₀‖² = 25 / 27 < 1`) is a root of the forced characteristic polynomial.
- **Formalization repair (`InterventionalStability.lean`)**: `ForcingIntervention.toIntervenedVAR_acyclic_stable_finite_irf` establishes forcing stability for strictly lower-triangular `VAR(p)` models of arbitrary order `p`, and `ForcingIntervention.isStable_toIntervenedVAR_of_lowerTriangular_le_two` establishes forcing stability for non-strictly lower-triangular `VAR(p)` models at the sharp threshold `p ≤ 2`.

### 5. Forecast Error Covariance Summand Definiteness (`appendices/C-counterfactuals.tex`, line 27)

- **Source statement (`arXiv:2410.10502v1`, `appendices/C-counterfactuals.tex:27`, Section C.1)**:
  For the `h`-step forecast error covariance `Σ_X(h) = ∑_{i=0}^{h-1} Φ_i Σ_u Φ_i'`, Section C.1 states:
  > Note that each term in the sum is a positive definite matrix, and consequently, the MSE matrix is monotonically non-decreasing.
- **Note**: Even when `Σ_u` is positive definite (e.g., `Σ_u = I_2`), an impulse-response matrix `Φ_i` can be singular or zero (for `i ≥ 1` in strictly lower-triangular / finite-`MA` models, or whenever `Φ_i` drops rank), so `Φ_i Σ_u Φ_i'` is positive semidefinite rather than positive definite. Positive semidefiniteness suffices for Loewner monotonicity of `Σ_X(h)`.
- **Counterexample (`Errata.lean`)**: `erratumForecastSummand_not_posDef` uses the stable `janzingVAR` model from Section 3.2 with positive-definite unit noise covariance `Σ_u = 1` and proves that `Φ_1 * 1 * Φ_1ᵀ = !![0, 0; 0, 1 / 4]` is not positive definite (witnessed by `![1, 0]`) while `Φ_i * 1 * Φ_iᵀ = 0` for all `i ≥ 2`.
- **Formalization repair (`Forecasting.lean`)**: `forecastErrorCov_posSemidef_and_mono` establishes positive semidefiniteness (`PosSemidef`) of every summand `Φ_i Σ_u Φ_iᵀ`, positive semidefiniteness of `forecastErrorCov V covU h`, and Loewner monotonicity `h₁ ≤ h₂ → (forecastErrorCov V covU h₂ - forecastErrorCov V covU h₁).PosSemidef` under `covU.PosSemidef`.

## Source & Attribution

- **Title**: *A Practical Approach to Causal Inference over Time*
- **Author(s)**: Martina Cinquini, Isacco Beretta, Salvatore Ruggieri, Isabel Valera
- **Copyright**: Copyright © 2024 Martina Cinquini, Isacco Beretta, Salvatore Ruggieri, Isabel Valera (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.10502 (`arXiv:2410.10502v1`); DOI: https://doi.org/10.1609/aaai.v39i14.33626; Proceedings of the AAAI Conference on Artificial Intelligence 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized under standard Lean axioms**: The core mathematical definitions, theorems,
  propositions, examples, and appendix derivations across Sections 2–4 and Appendices A–C of
  `arXiv:2410.10502v1` (with general SDE interventions and Lasota's companion-form reduction
  formalized for finite-memory `FinSDE` dynamics as in `appendices/A-difference-equations.tex`
  fn. 2 via the geometrically weighted companion `FinSDE.toWeightedMarkovSDE`, RDE-to-SCM diagram
  commutation under continuity and SCM uniqueness or fiberwise
  contractivity, and the dynamical `VAR`/`T`-transform `hard-do` limit under large-`c` stability,
  discharged unconditionally for `p ≤ 2` lower-triangular `VAR`s). Five compiled source statement
  discrepancies (including exact characterizations where the text omits hypotheses) are documented
  in `## Formalization Notes`, with compiling counterexamples in [`Errata.lean`](Papers/arxiv_2410_10502/Errata.lean) and
  sharp amended theorems in the main modules.
- **Outside mathematical scope**: Empirical benchmarks, synthetic/real-world datasets (German,
  Pendulum training runs, US Census), neural baselines (`DLinear`, `TiDE`, `TSMixer`), and
  experimental figures in Sections 5, 7, and Appendix D; unproved literature citations and
  informal remarks regarding the Wold universal autoregressive approximation theorem
  (`wold1938study`, `Sections/04-interventions.tex:189`, `appendices/B-svar-properties.tex:14-22`),
  continuous-time RDE equilibration (`bongers2018causal`), and open future work on nonlinear
  SDE-to-SCM interventional commutation (Section A.4).

## Section-to-Module Mapping

| Source section / result | Lean module(s) | Main formalizations |
|:--- |:--- |:--- |
| §2–4 (`CausalEquations`, `IsMinimalExogParent`, `LinearSCM`, `scmCausalEffect`, `MarkovSDE`, `FinSDE`, `MarkovRDE`, `RandomDiffEq`, `VectorAR`, `StructuralVAR`, Definition 1, `timeCausalEffect`, `tTransform`, `AdditiveIntervention`, `ForcingIntervention`) | [`Defs.lean`](Papers/arxiv_2410_10502/Defs.lean) | Core SCM, difference-equation, VAR/SVAR, causal graph, causal effect, `T`-transform, and intervention definitions; SVAR-to-VAR equivalence (`StructuralVAR.isSolution_iff_toVectorAR`) and Gaussian linear SCM law |
| §2.3, §B.1 (determinantal stability, impulse responses) | [`VARPoly.lean`](Papers/arxiv_2410_10502/VARPoly.lean) | Determinantal stability (`VectorAR.IsStable`), `lagOne` invertibility, formal power series inverse `irfSeries_mul_lagSeries`, exponential IRF decay (`exists_irf_norm_bound`), and `tsum_irf_eq_lagOne_inv` |
| §B.1 (Wold `MA(∞)` representation) | [`WoldMA.lean`](Papers/arxiv_2410_10502/WoldMA.lean) | Stationary mean `woldMean`, Wold `MA(∞)` series `woldSeries`, pathwise remainder identity, `L²` uniqueness (`eq_woldSeries_of_isSolution`), and `integral_woldSeries_eq_woldMean` |
| §4.2, §B.2 (inverted pendulum, interventional stability) | [`InterventionalStability.lean`](Papers/arxiv_2410_10502/InterventionalStability.lean) | Additive stability preservation; inverted pendulum model (`pendulumVAR_isStable`, instability under `X^{(1)}` forcing, unconditional stability under `X^{(2)}` forcing); strictly lower-triangular acyclic finite-MA stability; sharp `p ≤ 2` lower-triangular forcing stability (`ForcingIntervention.isStable_toIntervenedVAR_of_lowerTriangular_le_two`) |
| §2.2, §A.1–A.3 (Example 1, Example 2, RDE-to-SCM commutation) | [`Equilibration.lean`](Papers/arxiv_2410_10502/Equilibration.lean) | `StronglyEquilibrates` / `WeaklyEquilibrates` and limsup equivalence; `OrdinaryDiffEq`, `FinOrdinaryDiffEq`, and RDE sample-path ODE characterization; sharp scalar linear RDE convergence under `|a ω| < 1`; SDE non-equilibration via Borel–Cantelli (`diffusion_eq_zero_of_stronglyEquilibrates`); general `RandomDiffEq.toCausalEquations` and discrete-time RDE-to-SCM hard-`do` commutation (`MarkovRDE.diagram_commutes`, `MarkovRDE.diagram_commutes_of_contractive`) |
| §3.1, §A.4 fn. 2 (SDE interventions, companion `FinSDE`) | [`FinSDECompanion.lean`](Papers/arxiv_2410_10502/FinSDECompanion.lean) | Companion-form reduction (`FinSDE.toMarkovSDE`, geometrically weighted `FinSDE.toWeightedMarkovSDE` recovering `toMarkovSDE` at `r = 1`, `stackedWeightedProcess`, `stackedNoise`, forward/reverse solution and continuity equivalences); general `FinSDEIntervention`, causal-parent `Valid`, and additive/forcing bridges |
| §A.4 (Theorem 2) | [`SDELasotaCore.lean`](Papers/arxiv_2410_10502/SDELasotaCore.lean), [`SDELasota.lean`](Papers/arxiv_2410_10502/SDELasota.lean) | Markov operator `MarkovSDE.markovOp`, Wasserstein Edelstein contraction on compact second-moment balls (`lasota_markovOp_invariant_distribution`), sample-path Lasota theorems (`lasota_invariant_distribution`, weighted companion `lasota_finSDE_invariant_distribution`), Lipschitz contraction/drift bounds (`Lf + Lg E[‖e‖] < 1`, `Lf² + Lg² E[‖e‖²] < 1`, `g ≡ 1, Lf < 1`, `finSDE_weighted_lipschitz_lasota`), and `2`-lag nonlinear witness (`twoLagNonlinearFinSDE_lasota`, `twoLagNonlinearFinSDE_nonvacuous_witness`) |
| §B.1 (Theorem 3, Cholesky/LDL) | [`LinearProcessBase.lean`](Papers/arxiv_2410_10502/LinearProcessBase.lean), [`LinearProcessCLT.lean`](Papers/arxiv_2410_10502/LinearProcessCLT.lean) | Two-sided autocovariance sum (`tsum_maAutocov_eq`), multivariate linear process CLT (`tendstoInDistribution_tTransform_maSeries`, `VectorAR.IsStable.tendstoInDistribution_tTransform`), canonical semidefinite `LDLT` and Cholesky identifications (`ldl_lower_eq_lagOne_inv`, `cholesky_eq_lagOne_inv_mul_sqrt`) |
| §2.1, §3.2, §4.1 (Theorem 1, items 1–2) | [`Equivalence.lean`](Papers/arxiv_2410_10502/Equivalence.lean) | Hard vs. soft SCM interventions (`IsHardIntervention`, `IsSoftIntervention`, additive/forcing satisfaction), Janzing (2018) cross-sectional independence (`janzingVAR_crossSectional_indepFun`), `VectorAR.varSCM`, graph inclusion/equality (`varSCM_causalGraph_le`, `varSCM_causalGraph_eq_of_no_cancel`), observational limit (`thm_var_to_scm_observational`, `thm_var_to_scm_expectations`), and transient `L²` coupling |
| §3.1–3.2, §4.1–4.2, §B.1 (Theorem 1, item 3, `CE^I_t → CE^I`) | [`InterventionalEquivalence.lean`](Papers/arxiv_2410_10502/InterventionalEquivalence.lean) | Deterministic additive temporal causal effect (`AdditiveIntervention.timeCausalEffect_eq` → `A(1)⁻¹ F`), exact SCM causal effects (`scmCausalEffect_eq`), `CE^I_t → CE^I` (`AdditiveIntervention.tendsto_timeCausalEffect_eq_scmCausalEffect`), `T`-transform asymptotic causal-effect correspondence, and interventional commutation (`thm_var_to_scm_additive`, `thm_var_to_scm_forcing`) |
| §4.2 (hard-`do` limit `F^{(i)} → +∞`) | [`HardDoLimit.lean`](Papers/arxiv_2410_10502/HardDoLimit.lean) | Exact `doSingle` Gaussian law (`hasLaw_gaussian_varSCM_doSingle`), Schur-complement weak convergence of `singleForcing` (`tendsto_singleForcing_scm_doSingle`), and dynamical `VAR` / `T`-transform hard-`do` limits (`tendsto_singleForcing_var_doSingle`, `tendsto_singleForcing_var_doSingle_of_lowerTriangular_le_two`) |
| §C.1 (observational forecasting) | [`Forecasting.lean`](Papers/arxiv_2410_10502/Forecasting.lean) | Recursive MSE-optimal VAR forecast (`varForecast_ae_eq_condExp`, `varForecast_mse_optimal`), error expansion, monotone PSD error covariance `forecastErrorCov`, and long-horizon convergence to `woldMean` |
| §3.1, §C.2–C.3 (interventional forecasting and counterfactuals) | [`Counterfactuals.lean`](Papers/arxiv_2410_10502/Counterfactuals.lean) | Additive and forcing interventional forecasts, MSE covariances, causal effect identities (`ForcingIntervention.tendsto_timeCausalEffect_eq_scmCausalEffect`), abduction residuals (`abductResiduals_ae_eq_noise`), counterfactual forward simulations, factual recovery, and trajectory shift `∑_{l ≤ k} Φ_l F` |
| §2.3, §4.1, §A.2, §B.2, §C.1 | [`Errata.lean`](Papers/arxiv_2410_10502/Errata.lean) | Concrete counterexamples for all five documented source statement discrepancies |

## Verification

Build and audit the entire formalization via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2410_10502
lake exe axioms --module Papers.arxiv_2410_10502
```
