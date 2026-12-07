# Formalization of *A survey on isothermal and isentropic Baer-Nunziato-type models*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source of `arXiv:2407.06919v1`
(`baer-nunziato-barotrop-arXiv-v1.tex`). Each item records a
discrepancy between a printed formula or statement and the corresponding mathematical identity on
the paper's own physical state space, together with a compiling Lean 4 counterexample witness and
the sharp amended theorem formalized under standard Lean axioms.

---

### 1. Fundamental derivative at fixed temperature vs. fixed entropy (Section 2.2)

- **Source location**: `baer-nunziato-barotrop-arXiv-v1.tex`, `\eqref{eq:sound-fdt-T-rho-general}`
  (line 355) and Example 2.1  (lines 390–396), `arXiv:2407.06919v1`.
- **Note**: Line 355 writes
  $\mathcal{G}_k(\rho_k, T_k) = 1 + \frac{\rho_k}{2 c_k(\rho_k, T_k)}
  \frac{\partial c_k}{\partial \rho_k}(\rho_k, T_k)$ and Example 2.1 evaluates
  $\mathcal{G}_k = \frac{\gamma_k + 1}{2}$ from
  $c_k(\rho_k, T_k) = \sqrt{\gamma_k T_k c_{v,k}(\gamma_k - 1)}$. Holding $T_k$ fixed gives
  $\frac{\partial c_k}{\partial \rho_k} = 0$ and hence $1 \ne \frac{\gamma_k + 1}{2}$ whenever
  $\gamma_k > 1$ (and the denominator carries an extra factor of $2$ compared to
  $\mathcal{G}_k = 1 + \frac{\rho_k}{c_k} \frac{\partial c_k}{\partial \rho_k}\rvert_{s_k}$).
- **Lean witness**: `Papers.arxiv_2407_06919.stiffenedGasFundamentalDeriv_isothermal_deriv_ne`
  in [`Model.lean`](Papers/arxiv_2407_06919/Model.lean).
- **Formalized statement**: Differentiating $\rho_k c_k(\rho_k, T_k(\rho_k^{-1}, s_k))$ at constant
  entropy $s_k$ (`\eqref{eq:sound-fdt-s-rho}`) yields
  $\mathcal{G}_k = \frac{\gamma_k + 1}{2}$
  (`stiffenedGasFundamentalDeriv_eq_isentropic` in [`Model.lean`](Papers/arxiv_2407_06919/Model.lean)).

---

### 2. Biorthonormality vs. Euclidean orthonormality of eigenvector bases (Section 3.1)

- **Source location**: `baer-nunziato-barotrop-arXiv-v1.tex`, Theorem 3.2
  (, lines 966–967) and Proposition 3.1
  (, line 1204), `arXiv:2407.06919v1`.
- **Note**: Both statements describe the constructed left and right eigenvector bases as
  "orthonormal", whereas the proof (line 1098) constructs biorthonormal bases satisfying
  $\mathbf{L}_n \mathbf{R}_n = \mathbf{I}$. Under the standard Euclidean inner product on
  $\mathbb{R}^{K(d+2)-1}$, the explicit acoustic right eigenvectors are neither unit-norm nor
  mutually orthogonal.
- **Lean witness**: `Papers.arxiv_2407_06919.not_orthonormal_rightEigenvectors_witness` in
  [`Eigenstructure.lean`](Papers/arxiv_2407_06919/Eigenstructure.lean).
- **Formalized statement**: Biorthonormality $\mathbf{L}_n \mathbf{R}_n = \mathbf{I}$,
  $\mathbf{R}_n \mathbf{L}_n = \mathbf{I}$, diagonalization
  $\mathbf{L}_n \mathbf{B}_n \mathbf{R}_n = \mathbf{\Lambda}_n$, and hyperbolicity
  (`leftEigenvectorMatrix_mul_rightEigenvectorMatrix`,
  `rightEigenvectorMatrix_mul_leftEigenvectorMatrix`,
  `leftEigenvectorMatrix_mul_transportMatrix_mul_rightEigenvectorMatrix`, and
  `hyperbolicity_transportMatrix` in [`Eigenstructure.lean`](Papers/arxiv_2407_06919/Eigenstructure.lean)).

---

### 3. Sign convention in the left acoustic eigenvector coupling coefficient $a_{k,l}^{\pm}$ (Section 3.1)

- **Source location**: `baer-nunziato-barotrop-arXiv-v1.tex`, `\eqref{eq:coeff-aklpm}` (lines
  1139–1141) and Proposition 3.1 (, line 1186), `arXiv:2407.06919v1`.
- **Note**: `\eqref{eq:coeff-aklpm}` writes
  $a_{k,l}^{\pm}:= (\alpha_k \bar{c}_k \beta_{k,l} \mp \delta_k^n \gamma_{k,l})
  (\bar{c}_k \pm \delta_k^n)$. Evaluating $-\mathbf{L}_{k,n} \mathbf{R}_{I,n}^k
  (\mathbf{R}_{I,n}^0)^{-1}$ from line 1102 yields instead
  $\tilde{a}_{k,l}^{\pm}:= (\pm \alpha_k \bar{c}_k \beta_{k,l} + \delta_k^n \gamma_{k,l})
  (\delta_k^n \mp \bar{c}_k)$. With the literal printed signs of `\eqref{eq:coeff-aklpm}`, the
  vector $\mathbf{l}_{k,+}$ fails the left-eigenvector equation
  $\mathbf{l}_{k,+}^T \mathbf{B}_n = (v_{k,n} + \bar{c}_k) \mathbf{l}_{k,+}^T$.
- **Lean witness**: `Papers.arxiv_2407_06919.not_leftEigenvector_paper_coeff_witness` in
  [`Eigenstructure.lean`](Papers/arxiv_2407_06919/Eigenstructure.lean).
- **Formalized statement**: Using `acousticCouplingCoeff` ($\tilde{a}_{k,l}^{\pm}$),
  `leftAcousticVec` satisfies the exact left-eigenvector equation
  (`vecMul_leftAcousticVec_transportMatrix`) and biorthonormality in
  [`Eigenstructure.lean`](Papers/arxiv_2407_06919/Eigenstructure.lean).

---

### 4. Acoustic functions $\Psi_{j,\pm}$ along material eigenvectors $\mathbf{r}_{I,k}$ (Section 3.3)

- **Source location**: `baer-nunziato-barotrop-arXiv-v1.tex`, Proposition 3.3 Part 3
  (, `\eqref{eq:RiemannInvariants-material}`, lines 1376 and
  1412–1421), `arXiv:2407.06919v1`.
- **Note**: Part 3 lists $\Psi_{j,\pm} = \mathbf{v}_j \cdot \mathbf{n} \pm \int
  (\bar{c}_j \rho_j)^{-1} dp_j$ ($j = 1, \ldots, K$) among the Riemann invariants of the material
  eigenvector $\mathbf{r}_{I,k}$ and states $\mathbf{r}_{I,k} \cdot \nabla_{\mathbf{w}} \Psi_{j,\pm}
  = 0$. However, the gradient expansion on line 1413 contains the material left-eigenvector term
  $-\mathrm{sgn}\frac{\kappa_0}{\alpha_j \sigma_j \bar{c}_j}\sum_{m=1}^{K-1}
  \tilde{a}_{j,m}^{\mathrm{sgn}} \mathbf{l}_{I,m}$, whose pairing with $\mathbf{r}_{I,k}$ gives
  $\mathbf{r}_{I,k} \cdot \nabla_{\mathbf{w}} \Psi_{j,\pm} =
  -\mathrm{sgn}\frac{\kappa_0}{\alpha_j \sigma_j \bar{c}_j} \tilde{a}_{j,k}^{\mathrm{sgn}}$
  (`fderiv_riemannPsiAcoustic_rightMaterialVec`), which is nonzero whenever
  $\tilde{a}_{j,k}^{\mathrm{sgn}} \ne 0$.
- **Lean witness**: `Papers.arxiv_2407_06919.not_riemannInvariant_psiAcoustic_material_witness`
  in [`MaterialRiemannInvariants.lean`](Papers/arxiv_2407_06919/MaterialRiemannInvariants.lean).
- **Formalized statement**: In the setting of `\eqref{eq:RiemannInvariants-material-other-d}`
  ($\mathbf{V}_I = \mathbf{v}_K$, $P_{m,l} = \beta_m p_l + p_m(1 - \beta_m)$), replacing the
  $2K$ functions $\Psi_{j,\pm}$ by the $2K$ physical invariants from
  `\eqref{eq:RiemannInvariants-material-other-a}`–`\eqref{eq:RiemannInvariants-material-other-d}`
  yields a complete system of $K(d+2) - 2$ material Riemann invariants with linearly independent
  gradients (`riemannInvariants_material_repaired` and
  `linearIndependent_fderiv_materialRiemannInv` in
  [`MaterialRiemannInvariants.lean`](Papers/arxiv_2407_06919/MaterialRiemannInvariants.lean)).

---

### 5. Pure-flux vs. quasi-conservative entropy–entropy flux compatibility (Section 4)

- **Source location**: `baer-nunziato-barotrop-arXiv-v1.tex`, `\eqref{sec:eep-3}` (line 1698) and
  lines 1878 and 2433, `arXiv:2407.06919v1`.
- **Note**: Lines 1878 and 2433 state that the isothermal and isentropic entropy–entropy
  flux pairs satisfy $\nabla_{\mathbf{u}} U(\mathbf{u})^T \mathbf{A}_i(\mathbf{u}) =
  \nabla_{\mathbf{u}} F_i(\mathbf{u})^T$ for the conservative flux Jacobian
  $\mathbf{A}_i(\mathbf{u}) = \partial \mathbf{f}_i / \partial \mathbf{u}$. Because
  $\alpha_k p_k(\rho_k) = \alpha_k p_k((\alpha_k \rho_k) / \alpha_k)$ depends explicitly on
  $\alpha_k$, differentiating $\mathbf{f}_i$ with respect to $\alpha_l$ produces an extra term
  $\sum_{k=1}^K p_k(\rho_k) v_{k,i} \, d\alpha_k$ (`isothermalEntropy_flux_fderiv_eq`,
  `isentropicEntropy_flux_fderiv_eq`).
- **Lean witnesses**: `Papers.arxiv_2407_06919.not_isothermalEntropy_pure_flux_compatibility` and
  `Papers.arxiv_2407_06919.not_isentropicEntropy_pure_flux_compatibility` in
  [`Entropy.lean`](Papers/arxiv_2407_06919/Entropy.lean).
- **Formalized statement**: The extra term cancels identically against
  $\nabla_{\mathbf{u}} U(\mathbf{u})^T \mathbf{G}_i(\mathbf{u})$ from the non-conservative
  operator under the entropy-conserving interfacial pressure closure, yielding full
  quasi-conservative compatibility
  $\nabla_{\mathbf{u}} U(\mathbf{u})^T (\mathbf{A}_i(\mathbf{u}) + \mathbf{G}_i(\mathbf{u})) =
  \nabla_{\mathbf{u}} F_i(\mathbf{u})^T$ (`isothermalEntropy_flux_compatibility` and
  `isentropicEntropy_flux_compatibility`), as well as pure-flux compatibility on
  fixed-$\boldsymbol{\alpha}$ variations (`isothermalEntropy_flux_compatibility_phasic`,
  `isentropicEntropy_flux_compatibility_phasic`) in [`Entropy.lean`](Papers/arxiv_2407_06919/Entropy.lean).

---

### 6. Sign in the $K$-th term of the coupled entropy Hessian quadratic form (Section 4.1)

- **Source location**: `baer-nunziato-barotrop-arXiv-v1.tex`, proof of Theorem 4.1
  (, line 1992), `arXiv:2407.06919v1`.
- **Note**: Line 1992 writes the $K$-th quadratic term as
  $\frac{1}{\alpha_K} (\mathbf{b}_K - a \mathbf{u}_K)^T \mathbf{U}_K''
  (\mathbf{b}_K - a \mathbf{u}_K)$, whereas $\partial \alpha_K / \partial \alpha_l = -1$ and the
  cross-term on line 1983 produce $+ a \mathbf{u}_K$ rather than $- a \mathbf{u}_K$.
- **Lean witness**: `Papers.arxiv_2407_06919.coupledEntropyHessian_minus_sign_ne` in
  [`EntropyConvexity.lean`](Papers/arxiv_2407_06919/EntropyConvexity.lean).
- **Formalized statement**: `coupledEntropyHessian_quadForm_eq`,
  `coupledEntropyHessian_posSemidef`, and `exists_nonzero_coupledEntropyHessian_quadForm_eq_zero`
  in [`EntropyConvexity.lean`](Papers/arxiv_2407_06919/EntropyConvexity.lean) prove the exact identity with
  $\mathbf{b}_K + a \mathbf{u}_K$ and establish positive semidefiniteness and degeneracy.

---

### 7. Uniqueness of interfacial pressures $P_{k,l}$ at a fixed velocity state and printed Abgrall–Saurel formula (Sections 4.1.1 & 4.2.1)

- **Source location**: `baer-nunziato-barotrop-arXiv-v1.tex`, Theorem 4.2
  (, lines 2045–2061),
  `\eqref{eq:abgrall-saurel-closure}` (lines 2110–2117), and Theorem 4.6
  (, lines 2462–2506),
  `arXiv:2407.06919v1`.
- **Note**:
  1. Theorems 4.2 and 4.6 state uniqueness of the interfacial pressures
     $P_{k,l} = \beta_k p_l + p_k (1 - \beta_k)$ for a given convex combination
     $\mathbf{V}_I = \sum_{k=1}^K \beta_k \mathbf{v}_k$. For a fixed velocity tuple with
     $K \ge 3$ and spatial dimension $d < K - 1$, the velocity differences
     $\mathbf{v}_i - \mathbf{v}_{i+1}$ are linearly dependent in $\mathbb{R}^d$, making the linear
     system for $P_{k,l}$ underdetermined.
  2. Line 2113 prints the $K = 2$ Abgrall–Saurel closure as
     $P_I = p_1 \frac{\alpha_2 \rho_2}{\rho} + p_2 \frac{\alpha_1 \rho_1}{\rho}$ with
     $\mathbf{V}_I = \frac{\alpha_1 \rho_1}{\rho} \mathbf{v}_1 +
     \frac{\alpha_2 \rho_2}{\rho} \mathbf{v}_2$ and states that it may violate the second law;
     this printed $P_I$ actually coincides with the $K = 2$ entropy-conserving closure
     (`\eqref{theroem:entropy-production-interfacial-states-special-2-isothermal}`), whereas the
     volume-weighted Abgrall–Saurel pressure $P_I = \alpha_1 p_1 + \alpha_2 p_2$ yields nonzero
     interfacial entropy production.
- **Lean witnesses**: `not_unique_interfacialPressure_fixedState_witness`,
  `eq_2113_entropyProd_eq_zero`, and `abgrallSaurel_entropyProd_ne_zero` in
  [`EntropyProduction.lean`](Papers/arxiv_2407_06919/EntropyProduction.lean).
- **Amended statements**: Uniqueness holds both when quantified over all velocity tuples in
  $d \ge 1$ (`unique_interfacialPressureClosure_of_forall_velocities`) and at a fixed velocity
  state whose consecutive differences $\mathbf{v}_i - \mathbf{v}_{i+1}$ are linearly independent
  (`unique_interfacialPressure_of_linearIndependent_velDiff`) in
  [`EntropyProduction.lean`](Papers/arxiv_2407_06919/EntropyProduction.lean).

---

### 8. Sign convention in isothermal mechanical relaxation entropy production (Section 4.1.2)

- **Source location**: `baer-nunziato-barotrop-arXiv-v1.tex`, Theorem 4.3
  (,
  `\eqref{eq:relaxation-entropy-constraints-mechanical-relaxation-isothermal}`, line 2161, and
  `\eqref{eq:velo-pres-relax-comp-thermo-isothermal}`, lines 2174–2175), `arXiv:2407.06919v1`.
- **Note**: Line 2161 writes $S_U^{p,v} = T_{\mathrm{ref}} \sum_{k=1}^K
  S_{\alpha\rho s, k}^{p,v} \le 0$ (omitting the minus sign from
  `\eqref{thermodynamics-properties-entropy-relaxation-total-isothermal}`, line 2134), while lines
  2174–2175 attach spurious minus signs to the phasic physical entropy production terms
  $S_{\alpha\rho s, k}^v$ and $S_{\alpha\rho s, k}^p$ computed from
  `\eqref{thermodynamics-properties-entropy-relaxation-isothermal}` (line 2144). Using the exact
  phasic physical entropy production from line 2144, $+T_{\mathrm{ref}} \sum_k
  S_{\alpha\rho s, k}^{p,v}$ is strictly positive out of equilibrium.
- **Lean witness**: `Papers.arxiv_2407_06919.isothermalMechanicalEntropyProd_missing_neg_pos_witness`
  in [`EntropyProduction.lean`](Papers/arxiv_2407_06919/EntropyProduction.lean).
- **Formalized statement**: Including the minus sign from line 2134 gives
  $S_U^{p,v} = -T_{\mathrm{ref}} \sum_k S_{\alpha\rho s, k}^{p,v} \le 0$
  (`isothermalMechanicalEntropyProd_eq`, `isothermalMechanicalEntropyProd_nonpos` in
  [`EntropyProduction.lean`](Papers/arxiv_2407_06919/EntropyProduction.lean)).

---

### 9. Index labeling in Theorem 5.1 Case (3) for isothermal pressure relaxation (Section 5.1.1)

- **Source location**: `baer-nunziato-barotrop-arXiv-v1.tex`, Theorem 5.1 Case (3) (line 2938) and
  proof (lines 2974 and 2985), `arXiv:2407.06919v1`.
- **Note**: Lines 2938 and 2974 state $\pi_1 = \pi_2 \ne \pi_3$, while the proof at line
  2985 writes $\rho_3^\infty = (C_1 / C_3) \rho_1^\infty$. That density relation corresponds to
  Special Case 3 ($\pi_1 = \pi_3 = 0 \ne \pi_2$, line 2882); under the literal condition
  $\pi_1 = \pi_2 = 10$, $\pi_3 = 0$, $C_k = 1$, $\alpha_k^0 = 1/3$, $p_k^0 = 1$, the unique
  equilibrium satisfies $\rho_3^\infty = p^\infty \ne p^\infty + 10 = (C_1 / C_3) \rho_1^\infty$.
- **Lean witness**: `Papers.arxiv_2407_06919.case3_proof_density_formula_ne_of_pi1_eq_pi2` in
  [`Relaxation.lean`](Papers/arxiv_2407_06919/Relaxation.lean).
- **Amended statements**: General $K$-component existence and uniqueness for arbitrary
  $\pi_1, \ldots, \pi_K$ (`existsUnique_isothermalPressureEquilibrium`) and the exact Case 3
  closed-form formula under $\pi_1 = \pi_3 = 0 \ne \pi_2$ (`isothermalPressureEquilibrium_case3`)
  in [`Relaxation.lean`](Papers/arxiv_2407_06919/Relaxation.lean).

---

### 10. Positivity of clamped equilibrium pressure in two-component chemical relaxation (Section 5.1.2)

- **Source location**: `baer-nunziato-barotrop-arXiv-v1.tex`, Theorem 5.2 (lines 3090–3093) and
  Algorithm 5.3 (, lines 3063–3085), `arXiv:2407.06919v1`.
- **Note**: Theorem 5.2 states unconditionally that Algorithm 5.3 yields a positive
  equilibrium pressure. When a phase is clamped to $\varepsilon > 0$ in Case (ii) or Case (iii),
  the formula $\rho_1^\infty = \frac{\tilde{c}_2^2 M - \alpha_2^\infty (\pi_2 - \pi_1)}{\alpha_2^\infty \tilde{c}_1^2 + \alpha_1^\infty \tilde{c}_2^2}$
  can produce $p^\infty < 0$ and $\rho_1^\infty < 0$ if $\alpha_2^\infty (\pi_2 - \pi_1) > \tilde{c}_2^2 M$
  (for example, at the paper's Table 1 water parameters at $T_{\mathrm{ref}} = 363.15\,\mathrm{K}$
  with $\varepsilon = 10^{-8}$, $\alpha_1^0 = 1 - 10^{-12}$, $\alpha_2^0 = 10^{-12}$, and
  $p_1^0 = p_2^0 = 1\,\mathrm{Pa} > 0$).
- **Lean witness**: `Papers.arxiv_2407_06919.chemRelaxTwoComp_neg_pressure_witness` in
  [`ChemIsentropicRelaxation.lean`](Papers/arxiv_2407_06919/ChemIsentropicRelaxation.lean).
- **Formalized statement**: Under the sharp threshold $(1 - \varepsilon)\pi_2 < \tilde{c}_2^2 M$ in
  Case (ii) and $\varepsilon \pi_2 < \tilde{c}_2^2 M$ in Case (iii) (with $\pi_1 = 0$),
  Algorithm 5.3 produces strictly positive equilibrium pressure and densities
  (`chemRelaxTwoCompEquilibrium_pos` in
  [`ChemIsentropicRelaxation.lean`](Papers/arxiv_2407_06919/ChemIsentropicRelaxation.lean)).

---

### 11. Exponent sign in the isentropic pressure–temperature equilibrium identity (Section 5.2)

- **Source location**: `baer-nunziato-barotrop-arXiv-v1.tex`, line 3311, `arXiv:2407.06919v1`.
- **Note**: Eliminating $\rho_2^\infty$ from $A_1 (\rho_1^\infty)^{\gamma_1} =
  A_2 (\rho_2^\infty)^{\gamma_2}$ and $B_1 (\rho_1^\infty)^{\gamma_1 - 1} =
  B_2 (\rho_2^\infty)^{\gamma_2 - 1}$ yields
  $(\rho_1^\infty)^{\gamma_2 - \gamma_1} = (A_2 / A_1)^{\gamma_2 - 1} (B_1 / B_2)^{\gamma_2}$,
  whereas line 3311 prints the exponent on the left-hand side as $\gamma_1 - \gamma_2$. The
  qualitative conclusion — that $(\rho_1^\infty, \rho_2^\infty)$ is uniquely determined
  independently of initial data when $\gamma_1 \ne \gamma_2$ and generically violates saturation —
  is unaffected.
- **Lean witness**: `Papers.arxiv_2407_06919.isentropic_pT_relax_printed_exponent_ne` in
  [`ChemIsentropicRelaxation.lean`](Papers/arxiv_2407_06919/ChemIsentropicRelaxation.lean).
- **Formalized statement**: `Papers.arxiv_2407_06919.isentropic_pT_relax_overdetermined` in
  [`ChemIsentropicRelaxation.lean`](Papers/arxiv_2407_06919/ChemIsentropicRelaxation.lean) proves the exact exponent
  identity $(\rho_1^\infty)^{\gamma_2 - \gamma_1} =
  (A_2 / A_1)^{\gamma_2 - 1} (B_1 / B_2)^{\gamma_2}$ together with uniqueness and the saturation
  obstruction.

## Source & Attribution

- **Title**: *A survey on isothermal and isentropic Baer-Nunziato-type models*
- **Author(s)**: Maren Hantke, Siegfried Müller, Aleksey Sikstel, Ferdinand Thein
- **Copyright**: Copyright © 2024 Maren Hantke, Siegfried Müller, Aleksey Sikstel, Ferdinand Thein (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.06919 (`arXiv:2407.06919v1`); arXiv physics.flu-dyn (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization covers all analytical theorems, propositions, thermodynamic identities, relaxation algorithms, equilibrium existence/uniqueness results, and material-parameter calibration procedures in `arXiv:2407.06919v1` (`paper-BN-barotrop-arXiv-v1.tex` and `baer-nunziato-barotrop-arXiv-v1.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axiomatized theorems and zero `sorry`s.

**Scope boundaries**:
- The empirical path-conservative Runge–Kutta discontinuous Galerkin (RKDG) numerical simulations and multi-resolution grid-adaptation plots in Section 6 (, Figures 1–3) are outside the scope of formal mathematical proof; the analytical material-parameter calibration procedure and the physical initial states from Tables 1–3 are formalized and used as concrete intended-domain witnesses across hyperbolicity, characteristic fields, symmetrization, entropy convexity, and relaxation equilibrium theorems.
- Several statement and formula discrepancies identified in `arXiv:2407.06919v1` are documented with compiling Lean counterexamples on physical states and sharp amended theorems in `## Formalization Notes`.

## Shared Carriers & Namespace

All declarations are isolated inside `namespace Papers.arxiv_2407_06919` and stated on canonical Mathlib and PaperLib carriers:
- `EuclideanSpace ℝ (Fin d)` for spatial velocity, momentum, normal, and orthonormal tangent frame vectors.
- `Matrix`, `Matrix.IsSymm`, `Matrix.PosDef`, `Module.Basis`, `LinearIndependent`, and `OrthonormalBasis` for the block transport matrix, eigenvectors, Hessians, and symmetrizers.
- `HasFDerivAt`, `fderiv`, `HasDerivAt`, `ConvexOn`, and `StrictConvexOn` for characteristic fields, Riemann invariants, entropy–entropy flux compatibility, and convexity.
- `ConservationLaw.soundSpeed`, `ConservationLaw.strictConvexOn_comp_inv`, and `ConservationLaw.rarefactionIntegral` from `PaperLib.Analysis.ConservationLaw.BarotropicWave`.

## Section-to-Module Map

| Paper section & compiled results | Lean module | Key declarations |
|:--- |:--- |:--- |
| §2.1–2.3 State variables, saturation, mixture quantities, interfacial pressure balance, barotropic EoS & source carriers | [`Defs.lean`](Papers/arxiv_2407_06919/Defs.lean) | `PrimitiveState`, `ConservativeState`, `IsSaturated`, `extendAlpha`, `primToCons`, `consToPrim`, `PrimitiveVec`, `ConservativeVec`, `InterfacialPressureBalanced`, `interfacialPressure_sum_eq_zero_iff`, `fundamentalDeriv`, `BarotropicEos`, `StiffenedGasParams`, `RelaxationSources`, `IsConservativeSource` |
| §2.2 Examples 2.1–2.4 (stiffened gas, isothermal, isentropic, binary ideal gas chemical potential), §2.3 relaxation sources, §6.2 Tables 1–3 benchmarks | [`Model.lean`](Papers/arxiv_2407_06919/Model.lean) | `stiffenedGasInternalEnergy`, `stiffenedGasPressure`, `stiffenedGasEntropy`, `stiffenedGasFundamentalDeriv_eq_isentropic`, `isothermalStiffenedGasEos`, `isentropicStiffenedGasEos`, `idealGasMixtureChemPotential`, `pressureRelaxSources`, `velocityRelaxSources`, `herardMechanicalRelaxSources`, `chemRelaxTwoCompSources`, `chemRelaxThreeCompSources`, `table1VaporParams`, `table1LiquidParams`, `table2VaporCompressionLeft`, `table3LeftPrim`, `table3RightPrim` |
| §3.1 Block transport matrix $\mathbf{B}_n$ & Eigenvalues | [`Eigenvalues.lean`](Papers/arxiv_2407_06919/Eigenvalues.lean) | `phasicBlockB`, `couplingBlockA`, `transportMatrix`, `orthogonalTangentFrame`, `det_phasicBlockB_sub_scalar`, `det_transportMatrix_sub_scalar`, `det_transportMatrix_sub_scalar_eq_zero_iff` |
| §3.1 Eigenvectors & Hyperbolicity | [`Eigenstructure.lean`](Papers/arxiv_2407_06919/Eigenstructure.lean) | `rightTransportVec`, `leftTransportVec`, `rightAcousticVec`, `leftAcousticVec`, `rightMaterialVec`, `leftMaterialVec`, `rightEigenvectorMatrix`, `leftEigenvectorMatrix`, `leftEigenvectorMatrix_mul_rightEigenvectorMatrix`, `leftEigenvectorMatrix_mul_transportMatrix_mul_rightEigenvectorMatrix`, `hyperbolicity_transportMatrix`, `table3LeftPrim_hyperbolicity_witness` |
| §3.2 Characteristic fields | [`CharacteristicFields.lean`](Papers/arxiv_2407_06919/CharacteristicFields.lean) | `transportField_linearlyDegenerate`, `acousticField_directionalDeriv_eq`, `acousticField_genuinelyNonlinear`, `interfacialConvexVel`, `materialField_linearlyDegenerate`, `table3LeftPrim_charfield_witness` |
| §3.3 Riemann invariants — transport & acoustic waves (, Parts 1–2) | [`RiemannInvariants.lean`](Papers/arxiv_2407_06919/RiemannInvariants.lean) | `riemannPsiTransport`, `riemannPsiAlpha`, `riemannPsiAcoustic`, `riemannInvariants_transport`, `linearIndependent_fderiv_transportRiemannInv`, `riemannInvariants_acoustic`, `linearIndependent_fderiv_acousticRiemannInv` |
| §3.3 Riemann invariants — material waves (, Part 3) | [`MaterialRiemannInvariants.lean`](Papers/arxiv_2407_06919/MaterialRiemannInvariants.lean) | `fderiv_riemannPsiAcoustic_rightMaterialVec`, `not_riemannInvariant_psiAcoustic_material_witness`, `materialRiemannInv_vel`, `materialRiemannInv_massFlux`, `materialRiemannInv_momentumFlux`, `materialRiemannInv_totalEnthalpy`, `riemannInvariants_material_repaired`, `linearIndependent_fderiv_materialRiemannInv` |
| §3.4 Symmetrization | [`Symmetrization.lean`](Papers/arxiv_2407_06919/Symmetrization.lean) | `phasicSymmetrizer`, `phasicSymmetrizer_posDef`, `couplingSymmetrizerBlock`, `transportSymmetrizer`, `transportSymmetrizer_mul_transportMatrix_isSymm`, `transportSymmetrizer_posDef`, `symmetrization_transportMatrix`, `table3LeftPrim_symmetrization_witness` |
| §4.0–4.2 Entropy–entropy flux pairs & quasi-conservative compatibility | [`Entropy.lean`](Papers/arxiv_2407_06919/Entropy.lean) | `physicalConservativeDomain`, `isothermalMathEntropy`, `isentropicMathEntropy`, `baerNunziatoFlux`, `baerNunziatoNonCons`, `isothermalEntropy_flux_compatibility`, `isentropicEntropy_flux_compatibility`, `not_isothermalEntropy_pure_flux_compatibility` |
| §4.1–4.2 Convexity of mathematical entropy | [`EntropyConvexity.lean`](Papers/arxiv_2407_06919/EntropyConvexity.lean) | `phasicEntropyHessian`, `phasicEntropyHessian_posDef`, `coupledEntropyHessianBilin`, `coupledEntropyHessian_quadForm_eq`, `coupledEntropyHessian_posSemidef`, `exists_nonzero_coupledEntropyHessian_quadForm_eq_zero`, `convexOn_isothermalMathEntropy`, `not_strictConvexOn_isothermalMathEntropy`, `convexOn_isentropicMathEntropy`, `not_strictConvexOn_isentropicMathEntropy`, `table3LeftPrim_entropy_witness` |
| §4.1.1–4.1.2, §4.2.1–4.2.2 Interfacial closures & relaxation entropy production | [`EntropyProduction.lean`](Papers/arxiv_2407_06919/EntropyProduction.lean) | `interfacialPressureClosure`, `interfacialPressureBalanced_closure`, `interfacialEntropyProd_closure_eq_zero`, `unique_interfacialPressureClosure_of_forall_velocities`, `unique_interfacialPressure_of_linearIndependent_velDiff`, `isothermalMechanicalEntropyProd_nonpos`, `isothermalGibbsRelaxEntropyProd_nonpos`, `isothermalThreeCompChemEntropyProd_nonpos`, `isentropicHerardPressureEntropyProd_nonpos`, `isentropicHerardVelocityEntropyProd_nonpos` |
| §5 Velocity relaxation & §5.1.1 Isothermal pressure relaxation (, Theorem 5.1) | [`Relaxation.lean`](Papers/arxiv_2407_06919/Relaxation.lean) | `velocityRelaxEquilibrium`, `velocityRelaxEquilibrium_conserves`, `IsIsothermalPressureEquilibrium`, `existsUnique_isothermalPressureEquilibrium`, `isothermalPressureEquilibrium_case1`, `isothermalPressureEquilibrium_case2`, `isothermalPressureEquilibrium_case3` |
| §5.1.2 Chemical relaxation ($K=2, 3$: , ), §5.2 Isentropic pressure relaxation, §6.2.1 Calibration | [`ChemIsentropicRelaxation.lean`](Papers/arxiv_2407_06919/ChemIsentropicRelaxation.lean) | `chemRelaxTwoCompEquilibrium`, `chemRelaxTwoCompEquilibrium_unique`, `chemRelaxTwoCompEquilibrium_pos`, `chemRelaxThreeCompResidual`, `strictMonoOn_chemRelaxThreeCompResidual`, `existsUnique_chemRelaxThreeCompEquilibrium`, `isentropic_pT_relax_overdetermined`, `isentropicPressureResidual`, `existsUnique_isentropicPressureEquilibrium`, `calibrateVaporParams`, `calibrateLiquidParams`, `table2VaporCompressionLeft_equilibrium`, `table3LeftPrim_equilibrium`, `table3RightPrim_equilibrium` |

## Verification

Build and audit the full formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2407_06919'
```
