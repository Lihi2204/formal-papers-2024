# Large N Limit of Fuzzy Geometries Coupled to Fermions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Large N limit of fuzzy geometries coupled to fermions* by Masoud Khalkhali, Nathan Pagliaroli, and Luuk S. Verhoeven (`arXiv:2405.05056`, *Journal of Mathematical Physics*, DOI `10.1063/5.0220645`).

## Source & Attribution

- **Title**: *Large N limit of fuzzy geometries coupled to fermions*
- **Author(s)**: Masoud Khalkhali, Nathan Pagliaroli, Luuk S. Verhoeven
- **Copyright**: Copyright © 2024 Masoud Khalkhali, Nathan Pagliaroli, Luuk S. Verhoeven (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.05056 (`arXiv:2405.05056v1`); DOI: https://doi.org/10.1063/5.0220645; Journal of Mathematical Physics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, constructions, lemmas, propositions, theorems, and corollaries compiled in `main.tex` are formalized inside `namespace Papers.arxiv_2405_05056` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Several minor source typographical and hypothesis-omission discrepancies (missing positivity hypotheses in multi-trace assumptions, diagonal-coincidence integrability on `(A_{N, η})ᶜ`, small-`N` emptiness of `A_{N, η}`, the unshifted `½ a x²` bound, the `e^{-mk²}` Fourier kernel typo, the KO-dimension `0` pairing symmetry note, missing `N⁻²` and `g₄` factors, the `Tr(D⁴)` display typo, the variational `β₂` sign/prefactor, the signed numerator in the massive spectral density transformation, continuity of constituent observables in `thm:convergence_of_tracial_observables`, and the `sgn(x)` sign factor on `(-a, -b)` in `subeq:two_cut_problem_rho`) are documented with genuine-carrier counterexamples and sharp repairs under `## Formalization Notes` below.

All 19 figures included in `main.tex` are numerical plots illustrating spectral densities, phase transitions, and spectral variance curves; none define mathematical objects or proofs.

## Module Map

### Supporting Library Modules (`PaperLib/`)

- `PaperLib.LinearAlgebra.Determinant.BerezinGaussian`: characteristic-free Pfaffian and complex Berezin Gaussian integrals (`topIntegral_truncExp_pairBilin_eq_pfaffian`, `topIntegral_bivariateExp_eq_det`).
- `PaperLib.Probability.RandomMatrix.HermitianWeylIntegration`: GUE Weyl eigenvalue integration (`lintegral_gueMat_eigenvalues₀_eq_vandermonde`, `integral_gueMat_eigenvalues₀_eq_vandermonde`).
- `PaperLib.MeasureTheory.Integral.LogarithmicEnergy`: Frullani/Poisson identity and positive-definiteness of logarithmic and massive-logarithmic Coulomb energies.

### Paper Modules (`Papers.arxiv_2405_05056`)

1. **Fuzzy Geometry & Fermionic Matrix Models (Section 2)**
   - `Papers.arxiv_2405_05056.FuzzyGeometry`: KO-dimension signs, real spectral triples, Clifford modules, and type `(0, 1)` fuzzy geometry `fuzzyDiracOp`.
   - `Papers.arxiv_2405_05056.BarrettFuzzyDirac`: Barrett's characterization of commutator-type Dirac operators on matrix algebras (`barrett_fuzzy_dirac_char`, `barrett_fuzzy_dirac_converse`).
   - `Papers.arxiv_2405_05056.BosonicQuarticEnsemble`: bosonic quartic `(0, 1)`-fuzzy ensemble, Weyl reduction to eigenvalue densities, and trace expansions.
   - `Papers.arxiv_2405_05056.MassiveProductTriple`: finite massive spectral triple, even product grading/real structure, and order-one condition.
   - `Papers.arxiv_2405_05056.MassiveDiracSpectra`: exact spectra of `fuzzyDiracOp` and `massiveDiracOp`, odd-power trace vanishing, quadratic coupling shift `g₂ ↦ g₂ + 2 m² g₄`, complex Berezin determinant, and KO-dimension `0` pairing symmetry.
   - `Papers.arxiv_2405_05056.ReducedFermionicBasis`: real antisymmetric basis and bilinear splitting for the reduced (`β₂ = 1`) fermionic model.
   - `Papers.arxiv_2405_05056.ReducedFermionicPfaffian`: Pfaffian evaluation of the reduced fermionic integral yielding the `β₂ = 1` eigenvalue weight.

2. **Equilibrium Measure & Large-`N` Convergence (Section 3.1–3.2)**
   - `Papers.arxiv_2405_05056.EquilibriumDefs`: multi-trace interaction assumptions, logarithmic energy functional `multiTraceEnergy`, and candidate measures.
   - `Papers.arxiv_2405_05056.EquilibriumExistence`: tightness, weak lower semicontinuity, existence, uniqueness, and compact support of `equilibriumMeasure` (`thm:equilibrium_measure_exists`).
   - `Papers.arxiv_2405_05056.FermionicInteraction`: verification of the multi-trace assumptions for the fermionic quartic `(0, 1)`-fuzzy interaction (`prop:our_model_satisfies_assumptions`).
   - `Papers.arxiv_2405_05056.FermionicCounterexamples`: counterexamples establishing sharpness of the repaired positivity and Fourier kernel hypotheses.
   - `Papers.arxiv_2405_05056.EnsemblePartition`: eigenvalue partition functions, growth estimates, and normalization.
   - `Papers.arxiv_2405_05056.ConcentrationSets`: concentration sets `A_{N, η}`, compactness, eventual non-emptiness, and small-`N` emptiness counterexample.
   - `Papers.arxiv_2405_05056.PartitionLowerBound`: upper and lower bounds on `Z_{N, λ}` and complement concentration estimates.
   - `Papers.arxiv_2405_05056.DiagonalCoincidenceErrata`: diagonal-coincidence integrability counterexample for `lem:expectation_values_restrict`.
   - `Papers.arxiv_2405_05056.EmpiricalMeasureLimits`: empirical measure convergence on `A_{N, η}` (`lem:measures_for_AN_converge`).
   - `Papers.arxiv_2405_05056.LargeDeviationRestriction`: tail restriction bounds under repaired off-diagonal integrability hypotheses (`lem:expectation_values_restrict`).
   - `Papers.arxiv_2405_05056.TracialObservables`: large-`N` convergence of bounded continuous tracial observables (`thm:convergence_of_tracial_observables`).
   - `Papers.arxiv_2405_05056.TracialEstimatorConvergence`: convergence of trace-product observables and spectral dimension/variance estimators `d_s(t)`, `v_s(t)` to equilibrium integrals.
   - `Papers.arxiv_2405_05056.FermionicMomentFactorization`: exponential tail bounds, large-`N` polynomial moment factorization `⟨N⁻¹ Tr(H^{p₁}) … N⁻¹ Tr(H^{p_k})⟩ → ∏ ∫ x^{p_j} dμ_E(x)`, and diagonal matrix trace convergence for the fermionic quartic ensemble.
   - `Papers.arxiv_2405_05056.TracialObservableCounterexample`: middle-third Cantor equilibrium measure construction and counterexample showing `thm:convergence_of_tracial_observables` requires continuity of constituent functions.

3. **Fredholm Equations, Massless Models, Massive Estimators, and Multi-Fermion Remarks (Sections 3.3, 4, and 5)**
   - `Papers.arxiv_2405_05056.FredholmEquilibrium`: expanded energy, variational derivative and `β₂` sign repair, branch-cut kernels `K_{Σ, m}`, `R^n_{Σ, m}`, one-cut/two-cut Fredholm systems, and `m = 0` reduction.
   - `Papers.arxiv_2405_05056.HeatKernelTransform`: normalized heat kernels `k_H`, `k_D`, `k_{D²}`, and integral transforms relating `k_{D²}(-t)` and `k_{D²}(t)` to `k_H` and `k_D`.
   - `Papers.arxiv_2405_05056.ChebyshevBesselIntegrals`: explicit semicircular/Chebyshev integrals in terms of modified Bessel (`I_n`) and Bessel (`J_n`) functions.
   - `Papers.arxiv_2405_05056.GaussianHypergeometric`: convergence and power-series identities for `₂F₂(1/2, 3/2; 2, 3; ·)` and its derivatives.
   - `Papers.arxiv_2405_05056.GaussianMasslessModel`: exact Gaussian massless heat kernels `k_H(t)` (`I₁`), `k_{D²}(t)` (`₂F₂`), and `d_s(t)`, `v_s(t)` asymptotics.
   - `Papers.arxiv_2405_05056.QuarticOneCutHeatKernel`: exact quartic massless one-cut heat kernels `k_H(t)` and `k_{D²}(t)`.
   - `Papers.arxiv_2405_05056.MasslessDensities`: initial value theorem, `1 + a` spectral limits, exact one-cut/two-cut densities, Catalan/recursive moments, convolution moments, and second-order phase transition.
   - `Papers.arxiv_2405_05056.MasslessFredholmSolutions`: exact verification that `gaussianMasslessDensity`, `quarticOneCutDensity`, and `quarticTwoCutDensity` solve the massless Fredholm systems `OneCutMasslessSystem` and `TwoCutMasslessSystem`, together with self-convolution Dirac spectral limits `d_s(t) → 1` and `v_s(t) → 1`.
   - `Papers.arxiv_2405_05056.MassiveSpectralEstimators`: rescaled Fredholm kernel `K̃` (`m → ∞` and `m → 0+` limits) for the one-cut phase, mass transformation `eq:mass_transformation` (with sign repair), anomalous fermion force peak at `r = m`, mass shifts `d^m_s(t) = 2 t m² + d⁰_s(t)` and `v^m_s(t) = v⁰_s(t)`, and multi-fermion kernel/trace scaling.
   - `Papers.arxiv_2405_05056.MassiveTwoCutAsymptotics`: signed upper boundary root `sqrtSPlusTwoCut`, two-cut reduction and `sgn(x)` repair (`TwoCutFredholmSystemRepaired`) for `subeq:two_cut_problem_rho`, uniform `O(m⁻²)` bound and `φ_m → p` limit (`m → ∞`), and Poisson limit `(1 + β₂ / β) φ₀ x = p x` (`m → 0+`) on `[-a, -b] ∪ [b, a]`.

## Formalization Notes

The following statement discrepancies and tacit hypotheses in `main.tex` (`arXiv:2405.05056`) are paired with machine-checked counterexamples on genuine carriers and their sharp repaired formalizations, all proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Missing positivity `β > 0` and arity `k ≥ 2` in Assumption `ass:interaction_requirements` and Theorem `thm:equilibrium_measure_exists` (`main.tex:428–462`)**
   - *Source text*: Assumption `ass:interaction_requirements` introduces `β` without requiring `β > 0` (nor `k ≥ 2` for `k`-variable interactions).
   - *Counterexample*: `Papers.arxiv_2405_05056.erratum_beta_zero_nonunique` (`Papers/arxiv-2405.05056/FermionicCounterexamples.lean`) exhibits a continuous symmetric coercive convex interaction at `β = 0` whose energy functional admits distinct global minimizing probability measures (uniform laws on `[0, 1]` and `[-1, 0]`).
   - *Repair*: `Papers.arxiv_2405_05056.MultiTraceInteractionAssumptions` includes `0 < β` and `2 ≤ k`, under which `Papers.arxiv_2405_05056.equilibrium_measure_exists_unique` holds.

2. **Missing parameter-sign hypotheses in Proposition `prop:our_model_satisfies_assumptions` (`main.tex:523–530`)**
   - *Source text*: States that `U(x, y)` defines a model satisfying `ass:interaction_requirements` without stating sign/positivity requirements on `g₄`, `a`, `β₂`, and `β`.
   - *Counterexamples*: `Papers.arxiv_2405_05056.erratum_fermionic_neg_g4_unbounded` shows `y ↦ U(x, y) → -∞` and `minEnergy = ⊥` when `g₄ < 0`; `Papers.arxiv_2405_05056.erratum_fermionic_nonpos_a` shows failure of the logarithmic growth lower bound for `a ≤ 0` and translation-invariant non-uniqueness at `a = 0`.
   - *Repair*: `Papers.arxiv_2405_05056.fermionicInteractionAssumptions` requires `0 < g₄`, `0 < a`, `0 ≤ β₂`, `m ≠ 0`, and `0 < β`.

3. **Unshifted quadratic minorant `U(x, y) ≥ ½ a x²` in proof of `prop:our_model_satisfies_assumptions` (`main.tex:542`, `591`)**
   - *Source text*: Claims `U(x, y) ≥ (1 / 2) a x²` everywhere and uses `u(x) = (1 / 2) a x²`.
   - *Counterexample*: `Papers.arxiv_2405_05056.erratum_source_lit_half_ax_sq` shows that for `g₄ = 1, g₂ = -2, β₂ = 0, m = 1, a = 1`, the literal interaction `Papers.arxiv_2405_05056.fermionicInteractionSourceLit` is strictly less than `(1 / 2) a x²` along the diagonal `y = x` for all `x ∈ ℝ`.
   - *Repair*: `Papers/arxiv-2405.05056/FermionicInteraction.lean` proves the shifted minorant `u(x) = (1 / 2) a x² + C` (`Papers.arxiv_2405_05056.fermionicInteractionAssumptions_u_eq`), which retains logarithmic growth coercivity and integrability of `exp(-u)`.

4. **Gaussian exponent `e^{-m k²}` in Fourier pairing (`main.tex:564`)**
   - *Source text*: Displays `∫₀^∞ (1 / k) e^{-m k²} |\widehat{(ν - μ)}(k)|² dk` for the Fourier expansion of the massive logarithmic repulsion.
   - *Counterexample*: `Papers.arxiv_2405_05056.erratum_fourier_pairing_exp_mk_sq` evaluates the true kernel `e^{-|m| k}` on `μ = δ₀`, `ν = δ₁`, `m = 1`, `β₂ = 2`, obtaining `log 2`, whereas the literal `e^{-m k²}` integral is at most `1 / 2 < log 2`.
   - *Repair*: `PaperLib.MeasureTheory.Integral.LogarithmicEnergy` derives the exact Frullani identity with `e^{-|m| k}` (`m ≠ 0`, `MeasureTheory.integral_neg_log_sq_add_pos_diff_eq`).

5. **Missing `N⁻²` normalization factor in spectral dimension majorant (`main.tex:588`)**
   - *Source text*: Writes `F_N(λ) ≤ 2 t ∑_{i, j} (m² + (λ_i - λ_j)²) = (Sym_N 2 t (m² + (x - y)²))(λ)`.
   - *Counterexample*: `Papers.arxiv_2405_05056.erratum_spectralDim_sum_missing_inv_N_sq` shows at `N = 2, m = 1, t = 1, λ = 0` that the unnormalized sum evaluates to `8`, whereas `Sym₂` evaluates to `2`.
   - *Repair*: `Papers/arxiv-2405.05056/TracialEstimatorConvergence.lean` proves the sharp normalized bound `|F_N(λ)| ≤ Sym_N(2 t (m² + (x - y)²))(λ)` (`Papers.arxiv_2405_05056.spectralDimTracial_abs_le_symmAvg`).

6. **Small-`N` emptiness of concentration sets `A_{N, η}` (`main.tex:620–638`)**
   - *Source text*: States that `A_{N, η}` is non-empty for all `N` via compactly supported approximations; for small `N`, diagonal terms (`ι = const`) in `symmAvg k N U` can exceed the `η`-threshold.
   - *Counterexample*: `Papers.arxiv_2405_05056.erratum_aSet_empty_small_N` exhibits `U` satisfying `MultiTraceInteractionAssumptions 2 2 U` where `aSet 2 2 U (minEnergy 2 2 U).toReal 1 2 = ∅`.
   - *Repair*: `Papers.arxiv_2405_05056.eventually_nonempty_aSet` proves `A_{N, η}` is non-empty for all sufficiently large `N`, which suffices for the limit theorems.

7. **Diagonal-coincidence integrability on `(A_{N, η})ᶜ` in Lemma `lem:expectation_values_restrict` and Theorem `thm:convergence_of_tracial_observables` (`main.tex:507–511`, `643–685`)**
   - *Source text*: Assumes only integrability of `g(y) exp(-∑ u(y_j))` on `ℝ^m` to control `symmAvg m N g` against `exp(-N² Sym_N U)`.
   - *Counterexample*: `Papers.arxiv_2405_05056.erratum_expectation_restrict_diagonal_coincidence` gives a continuous symmetric nonnegative `g : ℝ² → ℝ` integrable against `exp(-(y₀² + y₁²))` on `ℝ²` such that `x ↦ symmAvg 2 N g x * eigenvalueWeight 2 2 U N x` fails to be integrable on `(A_{N, 1})ᶜ` for every `N ≥ 2` due to the diagonal `(x_i, x_i)` summands.
   - *Repair*: `Papers/arxiv-2405.05056/LargeDeviationRestriction.lean` (`Papers.arxiv_2405_05056.tendsto_integral_compl_aSet_zero`) and `Papers/arxiv-2405.05056/TracialObservables.lean` (`Papers.arxiv_2405_05056.tendsto_tracialObservable_equilibriumMeasure`) require integrability of all coincidence marginals `z ↦ g (z ∘ τ) * exp(-∑ j, h.u (z j))` (`Papers.arxiv_2405_05056.coincidence_integrable_of_pow_bound` verifies this automatically for all polynomial-growth majorants).

8. **Continuity of constituent observables in Theorem `thm:convergence_of_tracial_observables` (`main.tex:503–519`)**
   - *Source text*: States `lim_{N → ∞} ⟨F_N⟩_{p_N} = f(∫ f₁ dμ_E^{⊗ m₁}, …, ∫ f_r dμ_E^{⊗ m_r})` for bounded measurable `f_i` without requiring continuity of `f_i` (even when `f` is continuous at `∫ f_i dμ_E^{⊗ m_i}`).
   - *Counterexample*: `Papers.arxiv_2405_05056.erratum_tracialObservable_discontinuous_constituent` (`Papers/arxiv-2405.05056/TracialObservableCounterexample.lean`) constructs a multi-trace model whose unique equilibrium measure is the Cantor measure (`cantorProbMeasure`) and takes `f v = v 0`, `f₁ y = 1_{cantorSet}(y 0)`, yielding `⟨F_N⟩_{p_N} = 0` for all `N ≥ 1` while `f(∫ f₁ dμ_E) = 1`.
   - *Repair*: `Papers.arxiv_2405_05056.tendsto_tracialObservable_equilibriumMeasure` includes continuity of each `f_i`, under which weak convergence of empirical measures implies convergence of the constituent integrals.

9. **KO-dimension `0` real pairing symmetry (`main.tex:336–347`)**
   - *Source text*: Motivates the `β₂ = 1` real fermionic Pfaffian via a real Grassmann pairing `⟨J ψ, D ψ⟩` in KO-dimension `0`.
   - *Counterexample*: `Papers.arxiv_2405_05056.erratum_ko0_real_pairing_symmetric` shows that for any KO-dimension `0` real spectral triple (`J² = 1`, `J D = D J`, `D† = D`), the ungraded pairing `(ψ₁, ψ₂) ↦ ⟪J ψ₁, D ψ₂⟫` is symmetric rather than skew-symmetric.
   - *Repair*: `Papers/arxiv-2405.05056/ReducedFermionicBasis.lean` and `Papers/arxiv-2405.05056/ReducedFermionicPfaffian.lean` construct the chirally graded antisymmetric bilinear form `Papers.arxiv_2405_05056.reducedFermionicForm` (`(ψ₁, ψ₂) ↦ Re ⟪J ψ₁, Γ D ψ₂⟫`) and evaluate its Grassmann Pfaffian to the `β₂ = 1` eigenvalue weight (`Papers.arxiv_2405_05056.reducedBerezinIntegral_abs_eq_prod_eig`).

10. **Cross-term factor in quartic massive Dirac trace expansion (`main.tex:1109`)**
    - *Source text*: Displays `Tr((D_{fuzzy} ⊗ σ₁ + m ⊗ σ₂)⁴) = 2 Tr(D_{fuzzy}⁴) + 2 m² Tr(D_{fuzzy}²) + 2 m⁴`.
    - *Counterexample*: `Papers.arxiv_2405_05056.erratum_trace_pow_four_display` checks `N = 2`, `H = diag(1, -1)`, `m = 1`, obtaining `Tr(D⁴) = 104` versus `82` for the literal RHS.
    - *Repair*: `Papers.arxiv_2405_05056.trace_massiveDiracOp_pow_four` proves `Tr(D⁴) = 2 Tr(D_{fuzzy}⁴) + 4 m² Tr(D_{fuzzy}²) + 2 N² m⁴`, from which the stated quadratic coupling shift `g₂ ↦ g₂ + 2 m² g₄` (`Papers.arxiv_2405_05056.massive_quartic_action_coupling_shift`) holds up to the additive constant.

11. **Sign and prefactor of the `β₂` integral in the variational equation (`main.tex:763–764`)**
    - *Source text*: Line 764 prints `-(β₂ / 2) ∫_Σ ((x - y) / (m² + (x - y)²)) ρ(y) dy` and drops odd-moment terms in the intermediate expansion before specializing to symmetric densities.
    - *Counterexample*: `Papers.arxiv_2405_05056.erratum_variational_eq_beta2_sign` evaluates the two sides on the uniform density on `[-1, 1]` at `g₄ = g₂ = m = a = x = 1`, `β = β₂ = 2`, obtaining `-20 + (1 / 4) log 5` versus literal `-20 - (1 / 4) log 5`.
    - *Repair*: `Papers/arxiv-2405.05056/FredholmEquilibrium.lean` proves the exact variational derivative with `+(β₂ / β)` (`Papers.arxiv_2405_05056.variational_force_integral_eq_moments`) and explicit symmetry reduction (`Papers.arxiv_2405_05056.variational_force_integral_eq_of_symm`).

12. **Missing sign factor `sgn(x)` on the negative cut `(-a, -b)` in `subeq:two_cut_problem_rho` (`main.tex:785`, `1118–1120`)**
    - *Source text*: Displays `ρ(x) = (√((x² - b²)(a² - x²)) / π) ((2 / β) 8 g₄ |x| + (β₂ / β) ∫_Σ K_{Σ, m}(x, y) ρ(y) dy)` on `Σ = [-a, -b] ∪ [b, a]`, which yields `-∫_Σ K̃(x, y) φ(y) dy` on `(-a, -b)` rather than `+∫_Σ K̃(x, y) φ(y) dy` in `eq:equation_for_phi` (`φ(x) = ρ(x) / √s_+(x)`).
    - *Counterexample*: `Papers.arxiv_2405_05056.erratum_twoCutFredholmSystem_phi_eq` (`Papers/arxiv-2405.05056/MassiveTwoCutAsymptotics.lean`) constructs via contraction mapping a smooth non-trivial solution to `TwoCutFredholmSystem` on `[-2, -1] ∪ [1, 2]` whose integral against `K̃(-3/2, y)` is strictly positive, so `eq:equation_for_phi` fails at `x = -3/2`.
    - *Repair*: `Papers.arxiv_2405_05056.TwoCutFredholmSystemRepaired` replaces `√((x² - b²)(a² - x²))` and `8 g₄ |x|` with `sqrtSPlusTwoCut a b x` and `8 g₄ x`, under which `Papers.arxiv_2405_05056.twoCutFredholmSystemRepaired_phi_eq` holds across both cuts `(-a, -b) ∪ (b, a)`.

13. **Missing coupling `g₄` in the quartic one-cut Catalan moment formula (`main.tex:1077`)**
    - *Source text*: Prints `(4 g₄ a² + 24 μ₂ + 4 g₂) C_n` instead of `(4 g₄ a² + 24 g₄ μ₂ + 4 g₂) C_n`.
    - *Counterexample*: `Papers.arxiv_2405_05056.erratum_oneCut_moment_missing_g4` evaluates both at `B = 4, g₄ = 1/3, g₂ = -1/12, a = 1`, where literal `24 μ₂` yields `13/6 ≠ 1`, whereas `24 g₄ μ₂` gives `μ₀ = 1`.
    - *Repair*: `Papers/arxiv-2405.05056/MasslessDensities.lean` proves `Papers.arxiv_2405_05056.quarticOneCut_even_moment_eq_catalan` with `24 g₄ μ₂`.

14. **Missing absolute value in the massive spectral density transformation `eq:mass_transformation` (`main.tex:1171`)**
    - *Source text*: Displays `(λ / √(λ² - m²)) ρ_{D_{fuzzy}}(√(λ² - m²))` for `|λ| > m`.
    - *Counterexample*: `Papers.arxiv_2405_05056.erratum_mass_transformation_signed_neg` (`Papers/arxiv-2405.05056/MassiveSpectralEstimators.lean`) proves this signed formula is strictly negative for every `λ < -m` where `ρ_D(√(λ² - m²)) > 0` (witnessed explicitly at `m = 1, λ = -2, ρ_D = 1` in `Papers.arxiv_2405_05056.erratum_mass_transformation_witness`).
    - *Repair*: `Papers.arxiv_2405_05056.rhoMassTransformed` uses `|λ| / √(λ² - m²)`, which is non-negative and satisfies the exact pushforward identity `Papers.arxiv_2405_05056.integral_mul_rhoMassTransformed_eq`.
