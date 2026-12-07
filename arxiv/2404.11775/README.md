# Multi-Species Space-Homogeneous Lenard-Bernstein Model (`arXiv:2404.11775v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Evan Habbershaw, Cory D. Hauck, Jingwei Hu, and Jeffrey R. Haack, *"A Nonlinear, Conservative, Entropic Fokker-Planck Model for Multi-Species Collisions"*, [`arXiv:2404.11775v1`](https://arxiv.org/abs/2404.11775) (`main.tex`).

## Source & Attribution

- **Title**: *A Nonlinear, Conservative, Entropic Fokker-Planck Model for Multi-Species Collisions*
- **Author(s)**: Evan Habbershaw, Cory D. Hauck, Jingwei Hu, Jeffrey R. Haack
- **Copyright**: Copyright © 2024 Evan Habbershaw, Cory D. Hauck, Jingwei Hu, Jeffrey R. Haack (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.11775 (`arXiv:2404.11775v1`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Mathematical scope**: All compiled definitions, lemmas, propositions, theorems, corollaries, numerical discretizations, and analytical benchmark checks across **Sections 2–7** and **Appendices A–B** of `arXiv:2404.11775v1` are formalized on canonical Mathlib/TauCeti/PaperLib carriers (`EuclideanSpace ℝ (Fin d)`, `∇`, `Δ`, `TauCeti.Probability.multivariateGaussianPDFReal`, `Matrix (Fin Nv) (Fin Nv) ℝ`, and Levy-Desplanques diagonal dominance).
- **Assumptions & boundaries**:
  - Velocity-space smoothness, positivity, exponential decay (`f`, `∇f`, `D(∇f)`), polynomial log-derivative growth, and differentiation under the integral sign in `t` on time domains `I : Set ℝ` (Assumption 3.1 of the paper) are represented explicitly by `IsAdmissibleVelocityDensity` and `IsSmoothTimeEvolution`, with explicit witness constructions for arbitrary isotropic Maxwellians, bimodal Maxwellian sums, and smooth time-varying Maxwellian trajectories.
  - Global-in-time kinetic PDE well-posedness and global existence/uniqueness of solutions to the macroscopic moment ODE system (Remark 3.8; trajectories are assumed as `IsMLBSolution` / `IsSmoothTimeEvolution` inputs) are outside the scope of this formalization, while Remark 3.8's minimum-temperature monotonicity (`minTemperature_monotoneOn`, `temperature_ge_min_initial`) and exponential convergence `u_i(t) → u^∞`, `T_i(t) → T^∞` (`tendsto_moments_equilibrium`, `coulomb_mlb_tendsto_equilibrium`) are fully proved along smooth trajectories on `Set.Ici t₀`. Explicit dynamic two-species forward-in-time trajectories on `Set.Ici 0` witness non-vacuity and strict entropy dissipation (`witness_twoSpecies_strict_entropy_dissipation`, `exists_twoSpecies_coulomb_mlb_trajectory`).
  - Numerical time-marching plots (Figures 1–2) are outside the scope of this formalization; Section 7 Tests 1 and 2 verify the exact initial Maxwellian admissibility, equilibrium invariants, rate-matching parameters, physical bounds, symmetries, and invertibility/mass conservation of the `80 × 80` implicit collision update matrix on `[-4, 4]` at `Δt = 0.2`.
  - In Section 7 Test 2 (`m_1 = 2, m_2 = 1`), the paper text writes `f_1(0, v) = M^{(1)}_{1, 0.5, 0.25}` (giving `θ_1 = 0.25`, `T_1(0) = m_1 θ_1 = 0.5`, and `T^∞ = 1/2`), whereas Figure 2b plots `T_1(0) = 0.25` and `T^∞ = 0.375 = 3/8` (corresponding to `θ_1 = 0.125`). Theorem `section7_test2_massRatio2` verifies both parameter choices.
  - Exact statement clarifications and compiling counterexamples for literal source formulas (Remark 3.6, Theorem 4.3, Lemma 4.5, Section 7 Test 2, and Appendix A) are documented in [Formalization Notes](#formalization-notes).

## Module Overview

| Module | Paper Sections | Key Contents |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2404_11775/Defs.lean) | Sections 2–4 | `Vel d`, macroscopic moments, `kineticEnergyDensity_eq`, `maxwellian`, Gaussian bridge and Lemma 2.2 moment/Laplacian identities, `vecDivergence`, `linearFokkerPlanckOp`, `pairwiseCollisionOp`, mixture parameters, `IsMLBSolution` (on `I : Set ℝ` with dynamic `lam`), conservation symmetries, parameter bounds, equilibria, and Boltzmann entropy. |
| [`AdmissibleDensity.lean`](Papers/arxiv_2404_11775/AdmissibleDensity.lean) | Sections 3–4 | `HasZeroBoundaryFlux`, whole-space divergence and integration-by-parts theorems (`integral_vecDivergence_eq_zero`, `integral_mul_vecDivergence_eq_neg`, `integral_vecDivergence_smul_id_eq_neg`), `IsAdmissibleVelocityDensity`, strict positivity of `numberDensity` and `temperature`, Fokker-Planck flux integrability, `IsSmoothTimeEvolution`, Maxwellian and bimodal witnesses. |
| [`MaxwellianEvolution.lean`](Papers/arxiv_2404_11775/MaxwellianEvolution.lean) | Sections 2–4 | Exact action `pairwiseCollisionOp_maxwellian_eq`, time derivative `hasDerivAt_maxwellian`, dominated-convergence differentiation under the integral sign (`isSmoothTimeEvolution_maxwellian`), and ODE criterion `isMLBSolution_maxwellian`. |
| [`ConservationLaws.lean`](Papers/arxiv_2404_11775/ConservationLaws.lean) | Section 3, Appendix B | Lemma 3.3 Fokker-Planck and pairwise moment identities, `IsPairwiseConservative`, Proposition 3.4 exact conservation-symmetry equivalence, Remark 3.6 symmetric mixture specialization (`symmetricMixtureTemperature`), moment and temperature ODEs, global invariants (`u^∞`, `T^∞ > 0`, Lemma 3.7), and binary-pair relaxation rates (Appendix B, Lemmas B.1–B.2). |
| [`EntropyHTheorem.lean`](Papers/arxiv_2404_11775/EntropyHTheorem.lean) | Section 4 | Single-species Fisher-information dissipation (Lemma 4.4), generic Maxwellian Laplacian identity (Lemma 4.5 with sign fix), inter-species decomposition (Lemma 4.6), cross-term dissipation and equilibrium characterization (Lemma 4.7), and multi-species H-theorem (`derivWithin_totalEntropy_le_zero`, `derivWithin_totalEntropy_eq_zero_iff`, Theorem 4.3). |
| [`EntropyWitnesses.lean`](Papers/arxiv_2404_11775/EntropyWitnesses.lean) | Section 4 | Sharpness counterexample `counterexample_theorem_HTheorem_no_coupling`, non-Maxwellian bimodal strict intra-species dissipation witness `witness_bimodal_strict_intra_dissipation`, and forward-in-time (`Set.Ici 0`) two-species M-LB trajectory witness `witness_twoSpecies_strict_entropy_dissipation`. |
| [`RelaxationMatching.lean`](Papers/arxiv_2404_11775/RelaxationMatching.lean) | Section 5 | Boltzmann-Coulomb coefficient `coulombXi`, relaxation rates (`boltzCMomentumRate`, `boltzCTemperatureRate`, `mlbMomentumRate`, `mlbTemperatureRate`), `IsRateMatchedPair`, explicit formulas `(matchedAlpha, matchedBeta, matchedGamma)` (Theorem 5.1), Remark 5.2 symmetry transfer, Lemma 5.3 parameter bounds, `proposedCollisionFreq`, threshold `massThresholdMu`, and Theorem 5.4. |
| [`AsymptoticConvergence.lean`](Papers/arxiv_2404_11775/AsymptoticConvergence.lean) | Section 3 | Remark 3.8 `mixtureTheta_pos_of_admissible`, `derivWithin_temperature_min_nonneg`, interval monotonicity `minTemperature_monotoneOn`, uniform lower bound `temperature_ge_min_initial`, and global exponential convergence `u_i(t) → u^∞`, `T_i(t) → T^∞` (`tendsto_moments_equilibrium`, `coulomb_mlb_tendsto_equilibrium`). |
| [`ImplicitNumerics.lean`](Papers/arxiv_2404_11775/ImplicitNumerics.lean) | Section 6 | Backward Euler moment update `IsBEMomentStep`, discrete momentum/energy conservation, `IsGSTIterStep` conservation (for fixed and Coulomb frequencies), 1D conservative tridiagonal matrix `collisionMatrixG`, mass conservation, equilibrium kernel, and Levy-Desplanques invertibility (`IsUnit`) of `implicitUpdateMatrix` with concrete witness. |
| [`PirnerComparison.lean`](Papers/arxiv_2404_11775/PirnerComparison.lean) | Appendix A | Two-species ratios (`pirnerRateCoeff12`, `pirnerRateCoeff21`, `pirnerEpsilon`), `IsTwoSpeciesConservationParams`, `IsPirnerAdmissible`, derivation of `IsPhysicallyAdmissibleParams`, positive and strict-separation witnesses, and Appendix A print-typo counterexamples. |
| [`CoulombSynthesis.lean`](Papers/arxiv_2404_11775/CoulombSynthesis.lean) | Sections 3, 5, 6, 7 | Remark 3.6 print-typo counterexample, Corollary 5.5 synthesis (`coulomb_mlb_synthesis`, `coulomb_mlb_binary_deriv_rates`), dynamic non-equilibrium Coulomb trajectory witness `exists_twoSpecies_coulomb_mlb_trajectory`, kinetic Backward Euler moment derivation `kineticBEStep_implies_beMomentStep`, and Section 7 Test 1 & Test 2 benchmarks. |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2404_11775
lake exe axioms --module Papers.arxiv_2404_11775
```

## Formalization Notes

All items below refer to the compiled LaTeX source `main.tex` (`arXiv:2404.11775v1`). Every discrepancy has an explicitly verified Lean 4 witness or counterexample on positive/admissible carriers alongside the repaired statement under standard Lean axioms.

### 1. Remark 3.6 — Index typo in symmetric mixture temperature denominator

- **Source location**: `main.tex` (`arXiv:2404.11775v1`), Section 3, Remark 3.6, line 478 (fourth displayed equation of the remark, Eq. (19)).
- **Discrepancy**: In the relative-velocity denominator of $T_{i,j}$, the printed expression writes
  $$(\rho_i \lambda_{i,j} + \rho_j \lambda_{i,j})(n_i \lambda_{i,j} + n_j \lambda_{j,i})$$
  repeating $\lambda_{i,j}$ on $\rho_j$ instead of $(\rho_i \lambda_{i,j} + \rho_j \lambda_{j,i})(n_i \lambda_{i,j} + n_j \lambda_{j,i})$ (contrast line 464 for $\delta_{i,j}$ in Eq. (18) of the same remark, which uses $\rho_i \lambda_{i,j} + \rho_j \lambda_{j,i}$). Whenever $\lambda_{i,j} \ne \lambda_{j,i}$ and $\mathbf{u}_i \ne \mathbf{u}_j$, the printed formula does not agree with the symmetric mixture temperature induced by $\alpha_{i,j}$ and $\delta_{i,j}$.
- **Counterexample**: `Papers.arxiv_2404_11775.counterexample_symmetricMixtureTemperature_print_typo` in [`CoulombSynthesis.lean`](Papers/arxiv_2404_11775/CoulombSynthesis.lean) exhibits positive two-species masses, densities, temperatures, and collision frequencies ($\lambda_{0,1} = 1$, $\lambda_{1,0} = 2$) where the printed formula disagrees with `symmetricMixtureTemperature`.
- **Repaired formulation**: `Papers.arxiv_2404_11775.symmetricMixtureTemperature` and `Papers.arxiv_2404_11775.isModelSymmetric_symmetricMixture` in [`ConservationLaws.lean`](Papers/arxiv_2404_11775/ConservationLaws.lean).

### 2. Theorem 4.3 and Lemma 4.7 — Strict coupling and positivity in the equilibrium characterization

- **Source location**: `main.tex` (`arXiv:2404.11775v1`), Section 4, Theorem 4.3 (lines 605–627) and Lemma 4.7 (lines 845–853); see also Lemma 4.6 (line 809).
- **Discrepancy**: The literal statement of Theorem 4.3 assumes only the weak physical bounds $0 \le \alpha_{i,j}, \beta_{i,j} \le 1$ and $\gamma_{i,j} \ge 0$ of Assumption 4.1 (Eq. (25)), and asserts that $\frac{\partial \mathcal{H}}{\partial t} = 0$ holds if and only if every $f_i$ is a Maxwellian sharing common equilibrium velocity $\mathbf{u}^\infty$ and temperature $T^\infty > 0$. Likewise, Lemma 4.7 asserts the pairwise cross-term equilibrium equivalence without strict positivity of $\lambda_{i,i}$ and strict off-diagonal coupling ($\lambda_{i,j} > 0$, $\alpha_{i,j} < 1$, $\beta_{i,j} < 1$ for $i \ne j$), and Lemma 4.6 divides by $\lambda_{i,i}\theta_{i,i}$. When $\alpha_{i,j} = \beta_{i,j} = 1$ and $\gamma_{i,j} = 0$, the inter-species collision operators vanish identically even with $\lambda_{i,j} > 0$, so two distinct stationary Maxwellians satisfy the M-LB system with zero entropy dissipation without sharing bulk velocity or temperature.
- **Counterexample**: `Papers.arxiv_2404_11775.counterexample_theorem_HTheorem_no_coupling` in [`EntropyWitnesses.lean`](Papers/arxiv_2404_11775/EntropyWitnesses.lean) constructs two admissible 1D Maxwellians $f_0 = M_{1, 0, 1}$ and $f_1 = M_{1, e_0, 2}$ satisfying `IsSmoothTimeEvolution 1 2 (Set.Ici 0)`, `IsMLBSolution (Set.Ici 0)`, `0 < lam i j`, `IsPhysicallyAdmissibleParams`, `IsModelSymmetric`, and `derivWithin (fun s ↦ totalEntropy (fun i ↦ f i s)) (Set.Ici 0) 0 = 0`, yet violating the global equilibrium form.
- **Repaired formulation**: `Papers.arxiv_2404_11775.pairwise_entropy_dissipation_eq_zero_iff` and `Papers.arxiv_2404_11775.derivWithin_totalEntropy_eq_zero_iff` in [`EntropyHTheorem.lean`](Papers/arxiv_2404_11775/EntropyHTheorem.lean), adding the hypotheses `∀ i, 0 ≤ lam t i i`, `N = 1 → ∀ i, 0 < lam t i i`, and `∀ i j, i ≠ j → 0 < lam t i j ∧ α t i j < 1 ∧ β t i j < 1` (while `derivWithin_totalEntropy_le_zero` retains the weak bounds).

### 3. Lemma 4.5 — Sign of the Laplacian identity

- **Source location**: `main.tex` (`arXiv:2404.11775v1`), Section 4, Lemma 4.5 (lines 741–753 and proof line 793).
- **Discrepancy**: The first displayed identity of Lemma 4.5 (Eq. (35)) prints a minus sign on the right-hand side:
  $$\langle \log(f)\mathcal{L}(f, M_{n,\mathbf{u},\theta})\rangle = -\langle f\Delta_{\mathbf{v}}(\log(f) - \log(M_{n,\mathbf{u},\theta}))\rangle.$$
  Integration by parts from $\langle \nabla_{\mathbf{v}} f \cdot \nabla_{\mathbf{v}}(\log M - \log f)\rangle$ yields $-\langle f \Delta_{\mathbf{v}}(\log M - \log f)\rangle = +\langle f \Delta_{\mathbf{v}}(\log f - \log M)\rangle$, with no overall minus sign. The subsequent display Eq. (36) (lines 758–762) and Lemma 4.6 (lines 834–839) use the positive sign.
- **Counterexample**: `Papers.arxiv_2404_11775.counterexample_lemma_genericMaxwellianIdentity_sign` in [`EntropyHTheorem.lean`](Papers/arxiv_2404_11775/EntropyHTheorem.lean) evaluates $f = M_{1, 0, 1}$ and $M = M_{1, 0, 2}$ in $d = 1$, giving $-1/2$ on the left-hand side and $+1/2$ for the printed negated right-hand side.
- **Repaired formulation**: `Papers.arxiv_2404_11775.integral_log_mul_linearFokkerPlanckOp_eq_laplacian` in [`EntropyHTheorem.lean`](Papers/arxiv_2404_11775/EntropyHTheorem.lean).

### 4. Section 7, Test 2 — Initial Maxwellian parameter $\theta_1$ vs plotted temperature $T_1(0)$ in Figure 2b

- **Source location**: `main.tex` (`arXiv:2404.11775v1`), Section 7, lines 1560–1569 and Figure 2b (`fig2b.pdf`, lines 1580–1617).
- **Discrepancy**: Lines 1562–1569 specify $f_1(0, v) = M^{(1)}_{1, 0.5, 0.25}$ and $f_2(0, v) = M^{(1)}_{1, -0.25, 0.125}$ for both Test 1 ($m_1 = m_2 = 1$) and Test 2 ($m_1 = 2, m_2 = 1$). Since the third argument of $M^{(d)}_{n,\mathbf{u},\theta}$ is $\theta_i = T_i / m_i$ (Eqs. (3) and (8)), setting $\theta_1 = 0.25$ with $m_1 = 2$ yields initial temperature $T_1(0) = m_1 \theta_1 = 0.5$ and equilibrium temperature $T^\infty = 1/2 = 0.5$. In Figure 2b (`fig2b.pdf`), however, the plotted trajectories start at $T_1(0) = 0.25$ and $T_2(0) = 0.125$ and relax to $T^\infty = 0.375 = 3/8$, corresponding to $\theta_1 = T_1(0) / m_1 = 0.125$ ($f_1(0, v) = M^{(1)}_{1, 0.5, 0.125}$).
- **Lean verification**: `Papers.arxiv_2404_11775.section7_test2_massRatio2` in [`CoulombSynthesis.lean`](Papers/arxiv_2404_11775/CoulombSynthesis.lean) proves `equilibriumTemperature 1 m f0 = 1 / 2` for the literal text parameters and `equilibriumTemperature 1 m f0_fig2b = 3 / 8` for the initial temperatures displayed in Figure 2b.

### 5. Appendix A — Collision-rate ratio $\varepsilon$ typographical error

- **Source location**: `main.tex` (`arXiv:2404.11775v1`), Appendix A, Eq. (81), line 1645.
- **Discrepancy**: Line 1645 prints $\varepsilon = \frac{c_{1,2}}{c_{2,1}} = \frac{n_1}{n_2}\frac{\lambda_{1,2}}{\lambda_{1,2}}$, writing $\lambda_{1,2}$ in the denominator in place of $\lambda_{2,1}$. By the definitions of $c_{1,2} = \lambda_{1,2} / n_2$ and $c_{2,1} = \lambda_{2,1} / n_1$, the ratio is $\frac{n_1}{n_2}\frac{\lambda_{1,2}}{\lambda_{2,1}}$.
- **Counterexample**: `Papers.arxiv_2404_11775.counterexample_pirnerEpsilon_print_typo` in [`PirnerComparison.lean`](Papers/arxiv_2404_11775/PirnerComparison.lean).
- **Repaired formulation**: `Papers.arxiv_2404_11775.pirnerEpsilon` and `Papers.arxiv_2404_11775.pirnerRateCoeff_div_eq_pirnerEpsilon` in [`PirnerComparison.lean`](Papers/arxiv_2404_11775/PirnerComparison.lean).

### 6. Appendix A — Self-referential index typo in Eq. (82a)

- **Source location**: `main.tex` (`arXiv:2404.11775v1`), Appendix A, Eq. (82a), line 1656.
- **Discrepancy**: Eq. (82a) prints
  $$\alpha_{2,1} = 1 - \frac{\rho_1 \lambda_{1,2}}{\rho_2 \lambda_{2,1}}(1 - \alpha_{2,1}),$$
  writing $\alpha_{2,1}$ on the right-hand side instead of $\alpha_{1,2}$ (cf. Proposition 3.4, Eq. (12a), at line 356).
- **Counterexample**: `Papers.arxiv_2404_11775.counterexample_alpha21_self_ref_typo` in [`PirnerComparison.lean`](Papers/arxiv_2404_11775/PirnerComparison.lean) exhibits a positive, model-symmetric, physically admissible, and Pirner-admissible two-species tuple satisfying pairwise conservation where the printed equation fails.
- **Repaired formulation**: `Papers.arxiv_2404_11775.IsTwoSpeciesConservationParams` and `Papers.arxiv_2404_11775.isTwoSpeciesConservationParams_iff_conservationRelations` in [`PirnerComparison.lean`](Papers/arxiv_2404_11775/PirnerComparison.lean).
