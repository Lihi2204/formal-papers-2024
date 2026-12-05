# Formalization of Burger, Loy, and Rossi (`arXiv:2407.03375v1`)

Lean 4 formalization of M. Burger, N. Loy, and A. Rossi, *"Asymptotic and stability analysis of kinetic models for opinion formation on networks: an Allen-Cahn approach"* (`arXiv:2407.03375v1`, July 2024).

## Source & Attribution

- **Title:** Asymptotic and stability analysis of kinetic models for opinion formation on networks: an Allen-Cahn approach
- **Authors:** M. Burger, N. Loy, A. Rossi
- **Copyright:** © 2024 the author(s)
- **Source:** [https://arxiv.org/abs/2407.03375](https://arxiv.org/abs/2407.03375) (`arXiv:2407.03375v1`)
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty Disclaimer (CC BY 4.0 §5):** The original work and this adaptation are provided without warranties of any kind ("as is").
- **Adaptation Notice:** AI-generated Lean 4 translation and formalization of the mathematical definitions, assumptions, lemmas, theorems, remarks, and analytical benchmark evaluations from the compiled source `main.tex`. No endorsement by the original authors is implied.

## Modules

- `Papers/arxiv_2407_03375.lean`: umbrella re-export module for `Papers.arxiv_2407_03375`.
- `Papers/arxiv_2407_03375/Defs.lean`: positive connectivity domain $\mathbb{R}_+ = (0, \infty)$, weighted probability measure $\mathrm{d}\mu = g(c)\,\mathrm{d}c$, kinetic marginals, nonlocal Allen-Cahn and linear scattering operators, and Assumptions 1–5.
- `Papers/arxiv_2407_03375/AllenCahn.lean`: Section 2 derivation of the nonlocal Allen-Cahn equation (Eq. (14)), macroscopic ODE under statistical independence, stationary states ($0, 1, 1/2$), Gateaux derivative $\mathcal{D}'$, linearization at $0, 1, 1/2$, $L^\infty$ regularity of $G, \Gamma, G_\lambda$, and absence of negative eigenvalues for constant perturbations.
- `Papers/arxiv_2407_03375/PositiveSpectral.lean`: Krein–Rutman / Jentzsch positive eigenfunction theorem (`exists_pos_eigenfunction_integralOp`) for bounded strictly positive integral operators on $L^2(\mathbb{R}_+, \mu)$, proved via Schauder–Tychonoff / Fan–Glicksberg fixed point theory (`PaperLib.Topology.FixedPoint.FanGlicksberg`).
- `Papers/arxiv_2407_03375/ResolventEigenvalue.lean`: resolvent spectral argument (`exists_pos_eigenvalue_resolvent_eq_one`), repaired **Theorem 1** (Sec. 2.3), counterexample under Assumptions 1–2 alone (`counterexample_theorem1_no_pos_eigenvalue`), non-vacuity witness (`witness_theorem1_repaired`), and **Remark 1** (separable kernels).
- `Papers/arxiv_2407_03375/GeneralRelativeEntropy.lean`: Section 3.1 derivation of the Ochrombel linear scattering equation (Eq. (38)), normalized eigenpairs (Eq. (45)), micro-reversibility, and General Relative Entropy dissipation (**Lemma 1**, Eqs. (46)–(48)).
- `Papers/arxiv_2407_03375/ScatteringStability.lean`: Appendix quadratic entropy derivative, weighted Poincaré inequality (Appendix), exponential $L^2$ decay (Eq. (48)), **Theorem 2** (Sec. 3.1, Eq. (49)), and Section 3.2 continuous opinion model derivation and **Theorem 3** (Sec. 3.2, Eq. (60)).
- `Papers/arxiv_2407_03375/CoevolvingConnectivity.lean`: Section 4.1 continuous-time Poisson jump semigroup (Eq. (67)), repaired **Theorem 4** (Sec. 4.1, Eq. (72)) using Wasserstein-1 contractivity (`PaperLib.Probability.MarkovChain.Contractive.Ergodicity`), Case-1 counterexample for $\chi < 1/2$ (`counterexample_theorem4_small_chi`), and non-vacuity witness (`witness_theorem4_contractiveKernel`).
- `Papers/arxiv_2407_03375/CoevolvingOchrombel.lean`: Section 4.1 co-evolving Ochrombel derivation (Eq. (70)), Assumption 5 closure (`assumption3_coevolvingScatteringKernel`), **Theorem 5** (`coevolving_ochrombel_asymptotic_equilibrium`), and unconditional non-degenerate joint-hypothesis witnesses for Theorems 2, 3, and 5.
- `Papers/arxiv_2407_03375/CoevolvingAllenCahn.lean`: Section 4.2 co-evolving two-against-one derivation (Eq. (80)), stationary states (Eq. (81)), linearization around $0, 1, 1/2$, $L^\infty$ regularity of $\mathcal{B}_\lambda$, **Theorem 6** (Sec. 4.2), and unconditional witness (`witness_theorem6_coevolving_allenCahn`).
- `Papers/arxiv_2407_03375/NumericalModels.lean`: Section 5.1 explicit-implicit numerical scheme (`semiImplicitStep`) with $[0, 1]$-invariance, fixed points, and monotonicity; Section 5.2–5.4 benchmark densities, kernels, and exact analytical equilibrium evaluations; and Appendix spectral-gap counterexample (`counterexample_lemma1_without_poincare`).

## Main Results & Fidelity Mapping

| Paper Item | Location (`main.tex`) | Lean Declaration (`Papers.arxiv_2407_03375.*`) |
|---|---|---|
| Kinetic states, marginals, $\tilde{p}, \tilde{q}, m_w, M_w$ | `84-218` | `IsConnectivityDensity`, `IsKineticState`, `weightedPos`, `localMeanOpinion`, `totalMeanOpinion` |
| Nonlocal Allen-Cahn derivation & $\mathcal{D}'$ | `158-265` | `boltzmann_c_strong_rhs_eq_allenCahnRhs`, `hasDerivAt_nonlocalAllenCahnDiff`, `allenCahnLinearized_half` |
| Assumption 1 | `254-256` | `Assumption1` |
| Assumption 2 | `281-286` | `Assumption2` |
| Theorem 1 (Sec. 2.3) | `362-366` | `allenCahn_half_has_pos_eigenvalue_of_rate_lower_bound` (with `counterexample_theorem1_no_pos_eigenvalue`, `witness_theorem1_repaired`) |
| Remark 1 (separable kernels) | `369-387` | `remark1_separable_kernel_formula`, `remark1_separable_kernel_no_neg_eigenvalue` |
| Assumption 3 | `427-432` | `Assumption3` |
| Lemma 1 (Sec. 3.1 & Appendix) | `481-500, 934-980` | `generalRelativeEntropy_hasDerivAt_of_bdd`, `scattering_weightedMass_conserved_of_bdd`, `weighted_poincare_inequality`, `generalRelativeEntropy_exp_decay` |
| Theorem 2 (Sec. 3.1, Eq. (49)) | `502-507` | `ochrombel_asymptotic_equilibrium`, `witness_theorem2_ochrombel` |
| Assumption 4 | `557-562` | `Assumption4` |
| Theorem 3 (Sec. 3.2, Eq. (60)) | `593-599` | `continuous_opinion_asymptotic_equilibrium`, `witness_theorem3_continuous_opinion` |
| Theorem 4 (Sec. 4.1, Eq. (72)) | `683-693` | `bisiLoy_connectivity_equilibrium`, `bisiLoy_connectivity_equilibrium_of_chi_ge_half` (with `counterexample_theorem4_small_chi`, `witness_theorem4_contractiveKernel`) |
| Assumption 5 | `722-727` | `Assumption5` |
| Theorem 5 (Sec. 4.1) | `731-736` | `coevolving_ochrombel_asymptotic_equilibrium`, `witness_theorem5_coevolving_ochrombel` |
| Theorem 6 (Sec. 4.2) | `804-808` | `coevolving_allenCahn_half_has_pos_eigenvalue`, `witness_theorem6_coevolving_allenCahn` |
| Numerical scheme & benchmarks (Sec. 5) | `814-898` | `semiImplicitStep_mem_Icc`, `semiImplicitStep_mono`, `bProd_gExp_normalized_adjoint_and_equilibrium`, `cont_opinion_gExp_normalized_adjoint_and_equilibrium`, `isConnectivityDensity_gFatTail` |

## Formalization Notes

1. **Theorem 1 (Sec. 2.3, `main.tex:362-366`, `arXiv:2407.03375v1`):** Under Assumptions 1 and 2 alone, the ternary interaction rate $\Gamma(c)$ can decay to $0$ as $c \to \infty$ (so the zero-resolvent kernel $G_0(c, c_*) = 2 G(c, c_*) / \Gamma(c)$ need not lie in $L^\infty$). In `ResolventEigenvalue.lean`, `counterexample_theorem1_no_pos_eigenvalue` constructs explicit `counterexampleG` and `counterexampleOmega` satisfying every standing hypothesis of Section 2 and Assumptions 1–2, yet having no positive $L^1(\mu)$ eigenvalue $\lambda > 0$. Adding the uniform lower bound $\Gamma(c) \ge \gamma_0 > 0$ ($\mu$-a.e.) repairs the theorem (`allenCahn_half_has_pos_eigenvalue_of_rate_lower_bound`), verified non-vacuous by `witness_theorem1_repaired`.
2. **Lemma 1 / Appendix Poincaré constant (Sec. 3.1 & Appendix, `main.tex:481-497, 955-974`, `arXiv:2407.03375v1`):** The Appendix proof chooses $\psi(c_*) = \min_c B(c, c_*)$ and assumes $\nu_1 = \int_{\mathbb{R}_+} n(c) m^2(c) / \psi(c)\,g(c)\,\mathrm{d}c < \infty$. When $\inf_c B(c, c_*) = 0$ (e.g., $B_{\mathrm{decay}}(c, c_*) = e^{-c - c_*}$ with $g_{\mathrm{exp}}(c) = e^{-c}$), `counterexample_lemma1_without_poincare` (`NumericalModels.lean`) proves that no positive Poincaré constant $\nu_3 > 0$ exists under Assumption 3 alone. `ScatteringStability.lean` isolates the exact spectral-gap condition as `HasWeightedPoincareBound` (implied by any uniform positive lower bound `hasWeightedPoincareBound_of_uniform_lower_bound`) and establishes exponential decay and asymptotic equilibrium for Theorems 2, 3, and 5, each accompanied by an unconditional non-degenerate witness in `CoevolvingOchrombel.lean`.
3. **Theorem 4 (Sec. 4.1, Eq. (72), `main.tex:683-693`, `arXiv:2407.03375v1`):** Theorem 4 states that $\chi\,\mathrm{Lip}(P) < \frac{1}{2}$ guarantees a unique globally $W_1$-attractive equilibrium $g^\infty$. When $\chi < \frac{1}{2}$, a non-contractive kernel with $\mathrm{Lip}(P) = 1$ (such as `shiftedExpKernel` with $\chi = \frac{1}{4}$) satisfies $\chi\,\mathrm{Lip}(P) = \frac{1}{4} < \frac{1}{2}$ while admitting no invariant probability measure on $\mathbb{R}_+$ (`counterexample_theorem4_small_chi` in `CoevolvingConnectivity.lean`). The sharp condition is strict $W_1$-contractivity $\mathrm{Lip}(P) < 1$ with $\chi > 0$ and a finite first moment (`bisiLoy_connectivity_equilibrium`), which follows from $\chi\,\mathrm{Lip}(P) < \frac{1}{2}$ whenever $\chi \ge \frac{1}{2}$ (`bisiLoy_connectivity_equilibrium_of_chi_ge_half`), verified non-vacuous by `witness_theorem4_contractiveKernel`.
4. **Theorems 2, 3, and 5 (frozen equilibrium density and bundled eigenpair scoping):** In `CoevolvingOchrombel.lean`, `coevolving_ochrombel_asymptotic_equilibrium` (Theorem 5) analyzes the co-evolving Ochrombel equation (Eq. (70)) frozen at the equilibrium connectivity density `gInf` (without requiring `P`-stationarity of `gInf` or a time-varying `g(t)`), bypassing Theorem 4's $\chi\,\mathrm{Lip}(P) < \frac{1}{2}$ condition. Additionally, Theorems 2 (`ochrombel_asymptotic_equilibrium`), 3 (`continuous_opinion_asymptotic_equilibrium`), and 5 (`coevolving_ochrombel_asymptotic_equilibrium`) take the normalized eigenpair `(1, m)` as an explicit hypothesis via `IsNormalizedEigenpair` rather than constructing `m` via Krein–Rutman.
5. **Theorem 6 (Sec. 4.2, `main.tex:804-808`, `arXiv:2407.03375v1`):** The statement in `main.tex:805` mentions $B$ satisfying Assumption 3, although $B$ does not appear in Eq. (80) or Eq. (75); `coevolving_allenCahn_half_has_pos_eigenvalue` omits the unused $B$ parameter and proves existence of a positive eigenvalue $\lambda > 0$ around any positive stationary connectivity density $g^\infty$ for $\chi > 0$ without needing $\inf_c \Gamma^\infty(c) > 0$ (demonstrated by `witness_theorem6_coevolving_allenCahn`, where $\inf_c \Gamma^\infty(c) = 0$).
6. **Section 5.2 Figure 2 kernel (`main.tex:838, 862`, `arXiv:2407.03375v1`):** Line 838 omits the closing bound $\le 1$ in $\omega(c, c_*, c_{**}) = c\mathbb{1}\{|c_* - c_{**}| \le 1\}$ (present in the caption of Figure 2 at line 862), and the raw indicator vanishes outside $\{|c_* - c_{**}| \le 1\}$ whereas Assumption 1 requires $\omega > 0$. `NumericalModels.lean` formalizes both `ω₂Indicator` and the positive-floor variant `ω₂` satisfying `Assumption2`.
