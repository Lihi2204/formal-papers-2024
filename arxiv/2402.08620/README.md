# Quasineutral Multistability in an Epidemiological-Like Model for Defective-Helper Betacoronavirus Infection in Cell Cultures (`arXiv:2402.08620v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, equilibrium planes, spectral stability analysis, Lyapunov monotonicity and global existence, conservation laws, high-MOI particle accounting, variational equations, and fitting objective function from `arXiv:2402.08620v2`.

## Formalization Notes

The following discrepancies were identified and verified during formalization of
`arXiv:2402.08620v2`.

### 1. Non-semisimplicity of repeated eigenvalues on $\Pi_{V D}$ along $\iota V = \alpha$

- **Source location (`arXiv:2402.08620v2`)**: Section 4.1, Proposition 1, item (c), Eq. (19).
- **Source statement**: The text states that "All the eigenvalues are non-positive (and semisimple)".
- **Note**: All six eigenvalues are indeed nonpositive (`eigenvalues_planeVD_nonpos`), the two
  zero eigenvalues are semisimple both on the interior $V > 0$ (`finrank_ker_jacobian_planeVD_of_v_pos`)
  and along the shared boundary $V = 0, D > 0$ (`finrank_ker_jacobian_planeCDD_of_cd_zero`, where
  algebraic and geometric multiplicities are both $3$). However, along the resonance locus
  $\iota V = \alpha$ with $D > 0$, the eigenvalue $-\alpha$ has algebraic multiplicity $2$ (from
  $(X + \iota V)(X + \alpha)$) but geometric multiplicity $\dim \ker(DF + \alpha I) = 1$, because
  the $(3, 2)$ entry of $DF$ is $\iota V = \alpha \ne 0$ and couples the $C_D$ and $C_{DV}$
  coordinates into a nontrivial $2 \times 2$ Jordan block. (Similarly, along the separating line
  $\varepsilon_+(C, C_D) = 0$ on $\Pi_{C C_D}$ with $C > 0$, $0$ has algebraic multiplicity at
  least $3$ while $\dim \ker(DF) = 2$, proved in `not_semisimple_zero_planeCCD_on_critical_line`.)
- **Counterexample & repair (`Papers/arxiv_2402_08620/Equilibria.lean`)**:
  - Counterexample: `Papers.arxiv_2402_08620.not_semisimple_neg_alpha_planeVD_witness` proves that
    for every admissible parameter vector `p` and every $D > 0$, the point
    $(0, 0, 0, 0, \alpha/\iota, D) \in \Pi_{V D}$ satisfies
    $(X + \alpha)^2 \mid \chi_{DF}(X)$ while $\dim \ker(DF + \alpha I) = 1 < 2$.
  - Exact results proved: `Papers.arxiv_2402_08620.charpoly_jacobian_planeVD`,
    `Papers.arxiv_2402_08620.eigenvalues_planeVD_nonpos`,
    `Papers.arxiv_2402_08620.eigenvalues_planeVD_neg`,
    `Papers.arxiv_2402_08620.finrank_ker_jacobian_planeVD_of_v_pos`, and
    `Papers.arxiv_2402_08620.finrank_ker_jacobian_planeCDD_of_cd_zero`.

### 2. Boundary degeneracy at $C_D = 0$ on $\Pi_{C_D D}$

- **Source location (`arXiv:2402.08620v2`)**: Section 4.1, Eq. (20) and surrounding text, and
  Remark 1, item 4.
- **Source statement**: The equivalence $\lambda_+ \ge 0 \Leftrightarrow B \ge 1 + \beta + \delta$
  is stated across $\Pi_{C_D D} = \{(0, 0, C_D, 0, 0, D) \mid C_D, D \ge 0,\ (C_D, D) \ne (0,0)\}$.
- **Note**: At the boundary ray $C_D = 0, D > 0$ (which coincides with the $V = 0$ boundary
  of $\Pi_{V D}$), Eq. (17) gives $\lambda_+(0) = (-\alpha + |\alpha|)/2 = 0$
  identically regardless of $B$, $\beta$, and $\delta$. Consequently, $\lambda_+ < 0$ (or $> 0$)
  requires $C_D > 0$.
- **Counterexample & repair (`Papers/arxiv_2402_08620/Equilibria.lean`)**:
  - Counterexamples: `Papers.arxiv_2402_08620.eigCDDPlus_zero_of_cd_zero` proves $\lambda_+(0) = 0$
    for every parameter choice `p`, and
    `Papers.arxiv_2402_08620.eigCDDPlus_nonneg_iff_false_at_cd_zero` disproves both unguarded
    equivalences along $(0, 0, 0, 0, 0, D) \in \Pi_{C_D D}$ whenever $B < 1 + \beta + \delta$.
  - Sharp amended statements: `Papers.arxiv_2402_08620.eigCDDPlus_nonneg_iff`,
    `Papers.arxiv_2402_08620.eigCDDPlus_pos_iff`, and
    `Papers.arxiv_2402_08620.eigCDDPlus_neg_iff`, explicitly carrying the hypothesis $0 < C_D$.

### 3. Sign typo on $I_{DV}$ in the second formula for $V_f + D_f$

- **Source location (`arXiv:2402.08620v2`)**: Section 4.2, Eq. (36).
- **Source statement**: Substituting $I_V + I_{DV} = C_0$ (Eq. (33)) into
  $V_f + D_f = (m - 2 + B) C_0 + I_V$ (Eq. (35)), the paper writes
  $V_f + D_f = (m - 1 + B) C_0 + I_{DV}$.
- **Note**: Since $I_V = C_0 - I_{DV}$, substitution yields
  $(m - 2 + B) C_0 + (C_0 - I_{DV}) = (m - 1 + B) C_0 - I_{DV}$ (minus $I_{DV}$, not plus
  $I_{DV}$). The very next numbered equation (Eq. (37)) uses the correct upper
  bound $V_f + D_f \le (m - 1 + B) C_0$, which follows from $-I_{DV} \le 0$ rather than $+I_{DV}$.
- **Counterexample & repair (`Papers/arxiv_2402_08620/ConservationEstimates.lean`)**:
  - Counterexample: `Papers.arxiv_2402_08620.final_sum_eq_add_accumCDV_solution_counterexample`
    instantiates the global ODE solution `globalForwardSolution` on the benchmark parameters
    (`B = 100, β = 1/5, δ = 2, ι = 10, α = 1`) from `(1, 0, 0, 0, 5, 2)` ($m = 7$) and proves
    $0 < I_{DV}$ together with $V_f + D_f = (m - 1 + B) C_0 - I_{DV} \ne (m - 1 + B) C_0 + I_{DV}$.
  - Amended theorems: `Papers.arxiv_2402_08620.final_sum_eq_sub_accumCDVInf` proves
    $V_f + D_f = (m - 1 + B) C(0) - I_{DV}$ in the asymptotic limit $t \to +\infty$,
    `Papers.arxiv_2402_08620.next_passage_moi_bounds_Ioi` proves the bounds in Eq. (37),
    and `Papers.arxiv_2402_08620.finite_sum_eq_sub_accumCDV` /
    `Papers.arxiv_2402_08620.approx_extinction_sum_bounds` supply the exact finite-horizon
    residual and $\varepsilon$-cutoff forms.

### 4. Coefficient typo in the sixth component of the $\beta$-variational ODE

- **Source location (`arXiv:2402.08620v2`)**: Section 4.4, sixth component of the $\beta$-variational
  ODE (the same `\etaD` macro substitution also appears in the intermediate displayed equation for
  $\dot{C}_V + \dot{C}$ in Section 4.2 before Eq. (31) recovers the correct $(\beta + \delta)$
  coefficient upon integrating).
- **Source statement**: The non-homogeneous forcing term in $\frac{d}{dt}(\partial D/\partial \beta)$
  prints $-\frac{\alpha \eta_D}{\kappa^2} C_{DV} \frac{\partial \kappa}{\partial \beta}$ (where
  `\etaD` is macro-defined in the source as $\beta \eta$, not $\delta \eta$) and
  $\alpha \beta \frac{\partial \eta}{\partial \beta} \frac{C_{DV}}{\kappa}$, and the Jacobian
  entry prints $\frac{1}{\kappa}(\alpha \beta \eta + \alpha \eta_D)$ with the same
  `\etaD` macro. (Earlier, in the intermediate $\dot{C}_V + \dot{C}$ equation of Section 4.2, the
  same `\etaD` macro prints $-\alpha \eta_D C_{DV}/\kappa$, though the integrated equation and
  Eq. (31) immediately use the correct coefficient $\beta + \delta$.)
- **Note**: Differentiating the sixth ODE component
  $\dot{D} = \alpha \beta \eta (C_V + C_{DV}/\kappa) + \alpha \delta \eta (C_{DV}/\kappa) -
  \iota D (C + C_V)$ with respect to $\beta$ produces $\delta$ (not $\beta$) in the final two
  non-homogeneous terms:
  $+\alpha \delta \frac{\partial \eta}{\partial \beta} \frac{C_{DV}}{\kappa} -
  \frac{\alpha \delta \eta}{\kappa^2} C_{DV} \frac{\partial \kappa}{\partial \beta}$, and
  $\frac{1}{\kappa}(\alpha \beta \eta + \alpha \delta \eta)$ for the $\partial C_{DV}/\partial \beta$
  Jacobian coefficient. Since $\beta \in [0, 1]$ and $\delta > 1$, $\delta - \beta > 0$ holds for
  all admissible parameters.
- **Counterexample & repair (`Papers/arxiv_2402_08620/VariationalAndFitting.lean`)**:
  - Counterexamples: `Papers.arxiv_2402_08620.sourceBetaVarD_discrepancy_witness` proves that for
    every admissible parameter vector `p` and every state with $C_{DV} > 0$,
    `sourcePrintedBetaVarDForcing p x ≠ stateD (partialBetaVectorField p.B p.δ p.α x p.β)`, and
    `Papers.arxiv_2402_08620.sourceBetaVarD_jacobian_discrepancy_witness` proves that the literal
    printed coefficient $(\alpha \beta \eta + \alpha \eta_D)/\kappa$ strictly differs from
    `jacobianMatrix p x 5 3`.
  - Amended theorems: `Papers.arxiv_2402_08620.hasDerivAt_vectorFieldOfBeta`,
    `Papers.arxiv_2402_08620.betaVariationalRHS_coords`,
    `Papers.arxiv_2402_08620.hasDerivAt_betaVariational_of_family`, and
    `Papers.arxiv_2402_08620.exists_betaVariational_local_solution`.

## Source & Attribution

- **Title**: Quasineutral multistability in an epidemiological-like model for defective-helper betacoronavirus infection in cell cultures
- **Authors**: Juan C. Muñoz-Sánchez, J. Tomás Lázaro, Julia Hillung, María J. Olmo-Uceda, Josep Sardanyés, and Santiago F. Elena
- **Source**: <https://arxiv.org/abs/2402.08620> (`arXiv:2402.08620v2`, math.DS)
- **Copyright**: Copyright © 2024 the authors, retained under the source license.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal text: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The source material and its adaptations are provided "as is", without warranties of any kind (see Section 5 of the CC BY 4.0 license at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2402_08620.lean`, `Papers/arxiv_2402_08620/*.lean`), together with `README.md`, is an AI-generated adaptation translating and formalizing the mathematical definitions, propositions, lemmas, and proofs of `arXiv:2402.08620v2` into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Covered material**:
  - **Model & equilibrium classification (Sections 3 & 4.1)**: Parameter space (`Params`), 6D Euclidean state space `EuclideanSpace ℝ (Fin 6)` (`State`), mass-action ODE vector field (`vectorField`), dimensionless scaling invariance (`isSolutionOn_smul_inv`), explicit $6 \times 6$ Jacobian and Fréchet differentiability (`hasFDerivAt_vectorField`), the origin $\mathcal{O}$ and equilibrium planes $\Pi_{C C_D}$, $\Pi_{C_D D}$, $\Pi_{V D}$, and complete orthant equilibrium classification (`isEquilibrium_nonneg_iff`).
  - **Linearization spectra & local stability regimes (Section 4.1)**: Exact characteristic polynomials on $\mathcal{O}$, $\Pi_{C C_D}$, $\Pi_{C_D D}$, and $\Pi_{V D}$; semisimplicity of eigenvalues at $\mathcal{O}$ and of the zero eigenvalues on $\Pi_{C C_D}$, $\Pi_{C_D D}$ (interior and $C_D = 0, D > 0$ boundary), and $\Pi_{V D}$ (along with verified non-semisimplicity witnesses for $-\alpha$ on $\Pi_{V D}$ when $\iota V = \alpha, D > 0$ and for $0$ along the separating line on $\Pi_{C C_D}$); discriminant nonnegativity; eigenvalue sign criteria (`eigCDDPlus_nonneg_iff`, `eigCCDPlus_nonneg_iff`); and the three parameter-regime classification ($B > 1 + \beta + \delta$, $1 + \beta < B < 1 + \beta + \delta$ with `stability_intermediate_separating_line`, $0 < B < 1 + \beta$).
  - **Lyapunov monotonicity, global existence & uniform bounds (Sections 3 & 4.1–4.2)**: The biological Lyapunov energy $L(x) = V + D + B C_T$, monotonic decrease of $C_T$ and $L$, uniform bounds $V(t) + D(t) \le V(0) + D(0) + B C_T(0)$ on nonnegative trajectories, positive invariance of $[0, \infty)^6$, global forward existence `globalForwardSolution`, and intended-domain witnesses across all three parameter regimes.
  - **Conservation laws, asymptotic limits & next-passage MOI bounds (Section 4.2)**: Integrating-factor invariance of $\{C = 0\}$ and strict positivity $C(0) > 0 \implies C(t) > 0$, exact finite-time conservation laws with residual cell terms and $\varepsilon$-cutoff approximation bounds (`approx_extinction_sum_bounds`), asymptotic ($t \to +\infty$) identities for $V_f, D_f$ and $I_V + I_{DV} = C(0)$, asymptotic integral formulas for $\alpha, \iota, \iota / \alpha$, exact sum identities $V_f + D_f = (m - 2 + B) C_0 + I_V = (m - 1 + B) C_0 - I_{DV}$, next-passage MOI bounds, global convergence to $\Pi_{V D}$ for $V_0 > C_0$ (`tendsto_planeVD_of_high_V0`), and a concrete trajectory witness and counterexample.
  - **Universal convergence & global attractivity of $\Pi_{V D}$ (Sections 4.1–4.2)**: Universal convergence of every nonnegative trajectory to an equilibrium (`tendsto_equilibrium_of_globalForwardSolution`), monotonic helper-virus potential $U = V + (\eta/\kappa)(C_V + C_{DV})$ for $B \ge 1 + \beta + \delta$ (`monotoneOn_helperVirusPotential`), global convergence to $\Pi_{V D}$ and unconditional Section 4.2 estimates for arbitrary positive MOI $m > 0$ (`tendsto_planeVD_of_high_burst`, `section42_estimates_of_high_burst`), and a low-MOI ($m = 0.01$) intended-domain witness (`low_moi_high_burst_witness`).
  - **High-MOI one-wave particle accounting (Section 4.3)**: Case 1 ($V_0 > C_0, D_0 = 0$) and Case 2 ($V_0 > C_0 > D_0 > 0$) two-step invasion accounting and total yield formulas.
  - **Variational equations & fitting objective (Sections 4.4–4.5 & Appendix B)**: $\beta$-variational ODE derived via Schwarz symmetry (`hasDerivAt_betaVariational_of_family`) and instantiated on local $C^2$ flows (`exists_betaVariational_local_solution`), initial-condition variational ODE for globally Lipschitz $C^1$ flows, smooth solution families, and local $C^2$ flows of `vectorField p` (`exists_icVariational_local_solution`), and the GA sigmoidal cost function $\mathcal{F}$.
- **Out of formalization scope**: Numerical Runge–Kutta–Fehlberg trajectory integrations, phase/basin diagrams, experimental HCoV-OC43 cell-culture time series, and genetic-algorithm optimization runs (Sections 2, 4.1, 4.4, 4.5, and Appendices A, C, D) are empirical/numerical and not formalized.

## Module & Section Map

| Source Section (`arXiv:2402.08620v2`) | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section 3, Eqs. (1)–(13), Table 1; Section 4.1 (Proposition 1 sets) | [Model.lean](Papers/arxiv_2402_08620/Model.lean) | `Params`, `State`, `vectorField`, `isSolutionOn_smul_inv`, `jacobianMatrix`, `hasFDerivAt_vectorField`, `origin`, `planeCCD`, `planeCDD`, `planeVD`, `isEquilibrium_nonneg_iff` |
| Section 4.1 (Lemma 1, Proposition 1 spectra, Table 2, Remark 1) | [Equilibria.lean](Papers/arxiv_2402_08620/Equilibria.lean) | `charpoly_jacobian_origin`, `charpoly_jacobian_planeCCD`, `charpoly_jacobian_planeCDD`, `charpoly_jacobian_planeVD`, `eigCDDPlus_nonneg_iff`, `eigCCDPlus_nonneg_iff`, `stability_case_high_burst`, `stability_case_intermediate_burst`, `stability_intermediate_separating_line`, `stability_case_low_burst` |
| Sections 3 & 4.1–4.2 (global existence, invariance, boundedness & benchmark) | [LyapunovBoundedness.lean](Papers/arxiv_2402_08620/LyapunovBoundedness.lean) | `totalParticleEnergy`, `hasDerivAt_totalParticleEnergy`, `antitoneOn_totalCells`, `antitoneOn_totalParticleEnergy`, `viral_load_le_initial_energy`, `globalForwardSolution`, `nonnegOrthant_invariant_of_solution`, `paper_benchmark_witness` |
| Section 4.2 | [ConservationEstimates.lean](Papers/arxiv_2402_08620/ConservationEstimates.lean) | `stateC_eq_mul_exp_neg_integral`, `stateC_eq_zero_invariant`, `integral_C_add_CD_eq`, `integral_CV_add_C_eq`, `finite_sum_eq_sub_accumCDV`, `approx_extinction_sum_bounds`, `finalV_eq_at_infinity`, `finalD_eq_at_infinity`, `accumCVInf_add_accumCDVInf_eq`, `iota_div_alpha_eq_ratio_Ioi`, `final_sum_eq_sub_accumCDVInf`, `next_passage_moi_bounds_Ioi`, `tendsto_planeVD_of_high_V0`, `section42_global_solution_witness` |
| Sections 4.1 & 4.2 (global attractivity of $\Pi_{V D}$) | [GlobalAttractivity.lean](Papers/arxiv_2402_08620/GlobalAttractivity.lean) | `helperVirusPotential`, `hasDerivAt_helperVirusPotential`, `monotoneOn_helperVirusPotential`, `tendsto_equilibrium_of_globalForwardSolution`, `tendsto_planeVD_of_high_burst`, `section42_estimates_of_high_burst`, `low_moi_high_burst_witness` |
| Section 4.3 | [HighMoi.lean](Papers/arxiv_2402_08620/HighMoi.lean) | `highMoiCase1_sum_eq`, `highMoiCase1_finalD_lt_finalV`, `highMoiStep1_remV_gt_CD_iff`, `highMoiCase2_sum_eq` |
| Section 4.4, Section 4.5, Appendix B | [VariationalAndFitting.lean](Papers/arxiv_2402_08620/VariationalAndFitting.lean) | `hasDerivAt_etaOfBeta`, `hasDerivAt_kappaOfBeta`, `hasDerivAt_vectorFieldOfBeta`, `betaVariationalRHS_coords`, `hasDerivAt_betaVariational_of_family`, `exists_betaVariational_local_solution`, `hasDerivAt_icVariational_of_flowOfLipschitz`, `exists_icVariational_local_solution`, `sigmoidPenalty_strictMono`, `fittingCost` |
| Umbrella export | [../arxiv_2402_08620.lean](Papers/arxiv_2402_08620/) | Re-exports all modules above |
