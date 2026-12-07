# Symbolic Approximations to Ricci-flat Metrics Via Extrinsic Symmetries of Calabi-Yau Hypersurfaces

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, exact loci formulae, symmetry-graph characterizations, and analytical identities from Viktor Mirjanić and Challenger Mishra, *"Symbolic Approximations to Ricci-flat Metrics Via Extrinsic Symmetries of Calabi-Yau Hypersurfaces"* (`arXiv:2412.19778v2`).

## Scope

- **Explicit Open-Conjecture Hypotheses**: Five statements formulated in the source paper as open conjectures are defined as explicit `Prop` predicates and passed as hypotheses where assumed by the paper's conditional propositions:
  - `ExtrinsicSymmetriesConjecture` (`body.tex`, Conjecture 3.2),
  - `SelfSimilarityConjecture` (`body.tex`, Conjecture 6.1),
  - `GlobalExtremaConjecture` (`body.tex`, Conjecture 6.2),
  - `DerivativeBoundsConjecture` (`body.tex`, Conjecture 6.3),
  - `ProportionalMetricLocusConjecture` (`body.tex`, Conjecture 6.6).
- **Empirical Experiments & Heuristic Search Notes**: Neural-network training experiments (`cymyc`/JAX, ModNet, GNN benchmarks, salience histograms), Monte Carlo numerical integrations, least-squares coefficient tables, PySR symbolic-regression searches (empirical parts of Sections 2, 3.2, 4.1.1, 4.3, 5, and Appendices B–D), and the informal search-space criterion in Section 6.1 (Assumption 6.1, restricting attention to exact closed-form expressions rather than regression-fitted numerical constants) are empirical benchmarks and heuristic search guidelines rather than deductive theorems.
- **Source Discrepancies**: Seven minor algebraic, indexing, or hypothesis discrepancies in the compiled `arXiv:2412.19778v2` LaTeX source are documented with repaired statements and Lean counterexamples in [Formalization Notes](#formalization-notes).

## Module & Source Mapping

| Source Location (`arXiv:2412.19778v2`) | Lean Module | Key Definitions & Theorems |
| --- | --- | --- |
| §2.2, §2.3 (`eq:fermat_general_homo`–`eq:quintic`, `eq:fs_corr`–`eq:sigma_measure`) | `FermatHypersurfaces`, `FubiniStudyPullback` | `fermatPoly`, `fermatHypersurface`, `fermatTorusHypersurface_nonempty`, `fermatK3Hypersurface_nonempty`, `fermatQuinticHypersurface_nonempty`, `fermatSexticHypersurface_nonempty`, `rawFubiniStudyMatrix`, `normalizedFubiniStudyMatrix`, `hermMat_pullback_affineChart_fubiniStudyKahlerForm`, `integrationWeight`, `sigmaMeasure` |
| §3 (`prop:f_rot_sym`, `eq:symm_forms`, §3.2), Appendix E (`sec:chain_rule`) | `FermatHypersurfaces`, `DeterminantAndWirtinger` | `toricUnitary`, `permUnitary`, `conjProjectiveDiffeomorph`, `projSpectralMatrix`, `projPowerSum`, `projPowerSum_zero`, `not_projPowerSum_zero_eq_n`, `exists_factor_pow_iff_of_isPrimitiveRoot`, `not_exists_factor_pow_of_pow_eq_one_zero`, `not_exists_factor_pow_of_pow_eq_one_two`, `not_exists_factor_pow_of_pow_eq_one_four`, `realPartDeriv`, `wirtDelBar_wirtDel_comp_ofReal`, `hermMat_realIDelDelBar_comp` |
| §3.1 (`fig:k3_graph_sym`, `fig:tian_graph_sym`) | `FermatHypersurfaces`, `PseudoOriginMetrics` | `k3SymmetryGraph`, `tianYauSymmetryGraph`, `tianYauBiProjectiveZeroLocus`, `k3SymmetryGraph_perm_iso`, `tianYauSymmetryGraph_perm_iso`, `k3SymmetryGraphAutEquiv`, `tianYauSymmetryGraphAutEquiv` |
| §3.3 (`thm:hidden_sym`, `prop:sledgehammer`) | `ExtrinsicSymmetries` | `projDiffSym`, `ambientGradNormSqRatio`, `unitaryPolySym`, `unitaryPolySym_le_projDiffSym_gradNormSqRatio`, `ExtrinsicSymmetriesConjecture`, `sledgehammer_u1_symmetry` |
| §3.3.1 (`thm:closed_form_w`), Appendix A.1 (`lemm:pullbacked_fs_det`) | `DeterminantAndWirtinger`, `FubiniStudyPullback` | `det_add_vecMulVec_star`, `inv_add_vecMulVec_star`, `sum_X_mul_pderiv_of_isHomogeneous`, `euler_homogeneous_holomorphic`, `hypersurfacePullbackJacobian`, `pullbacked_fs_det`, `not_pullbacked_fs_det_proof_typos`, `closed_form_w`, `closed_form_w_scaled` |
| §4.1 (`prop:phi_by_norms`, `prop:not_norms_in_general`, `eq:mlp_by_norms`), Appendix A.2 | `FermatHypersurfaces`, `ExtrinsicSymmetries` | `modNetFeatures`, `phi_by_norms_of_extrinsic_sym`, `fermat_extrinsic_sym_invariance`, `not_norms_in_general_iff` |
| §4.2, §4.3 (`sec:01mixed`, `sec:phi_dwork`) | `FermatHypersurfaces`, `ExtrinsicSymmetries` | `mixed01Poly`, `mixed01_feature_factorization`, `mixed01_real_feature_factorization`, `dworkPoly`, `dworkPoly_gradNormSq`, `not_dworkPoly_gradNormSq_paper_formula`, `cefaluQuarticPoly` |
| §5 (`prop:flat_kahler_torus`, `body.tex:521`), §5.2 (`prop:sqrt_ansatz`) | `TorusFlatPotential`, `TorusAnsatzRefutation`, `DeterminantAndWirtinger` | `torusIncompleteBeta`, `hasDerivAt_torusIncompleteBeta`, `torusHolomorphicTopForm`, `torusFlatPotential`, `flat_kahler_torus_potential`, `flat_kahler_torus_unscaled_wirtDel`, `not_flat_kahler_torus_unscaled`, `not_torus_const_mul_s2_flat`, `sqrtAnsatzFun`, `l1GradNorm_sqrtAnsatzFun`, `sqrtAnsatzFun_solves_pde` |
| §6 (`conj:self_similarity`, power-scaling map, pseudo-origin & equimodular loci, Conjectures 6.2–6.3) | `FermatHypersurfaces`, `ExtrinsicSymmetries`, `PseudoOriginMetrics` | `fermat_power_embedding`, `not_fermat_power_embedding_paper_exponent`, `IsPseudoOrigin`, `pseudoOrigin`, `pseudoOrigin_isPseudoOrigin`, `IsEquimodular`, `equimodularPoint`, `equimodularLocus_nonempty`, `SelfSimilarityConjecture`, `GlobalExtremaConjecture`, `DerivativeBoundsConjecture` |
| §6.1 (`prop:pseudo_origin`, `prop:equimodular`, Conjecture 6.6, `prop:zero_param_fit`) | `PseudoOriginMetrics`, `EquimodularMetrics`, `ExtrinsicSymmetries` | `pseudo_origin_metric_eq_scalar_one`, `pseudo_origin_flat_metric`, `equimodular_pullback_fs_det`, `equimodular_flat_metric`, `equimodular_flat_metric_nonvacuous`, `ProportionalMetricLocusConjecture`, `affineS2`, `wirtHessian`, `pullback_sqrt_alpha_s2_metric`, `pullback_const_sqrt_s2_metric`, `zero_param_fit_coeff_metric_iff`, `zero_param_fit_alpha_iff`, `zero_param_fit_monge_ampere_iff`, `not_zero_param_fit_unrooted_alpha` |

## Source & Attribution

- **Title**: *Symbolic Approximations to Ricci-flat Metrics Via Extrinsic Symmetries of Calabi-Yau Hypersurfaces*
- **Author(s)**: Viktor Mirjanić, Challenger Mishra
- **Copyright**: Copyright © 2025 Viktor Mirjanić, Challenger Mishra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.19778 (`arXiv:2412.19778v2`); arXiv hep-th (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All references below are to the compiled LaTeX source of Viktor Mirjanić and Challenger Mishra, *"Symbolic Approximations to Ricci-flat Metrics Via Extrinsic Symmetries of Calabi-Yau Hypersurfaces"*, `arXiv:2412.19778v2`.

1. **Missing Primitivity and `n ≥ 1` Hypotheses in Proposition 3.1 (`body.tex:142-148`)**
   - **Discrepancy**: Proposition 3.1 states that if $\zeta^n = 1$ and $f : \mathbb{C} \to \mathbb{C}$ satisfies $f(z) = f(\zeta z)$, then there exists $g : \mathbb{C} \to \mathbb{C}$ with $f(z) = g(z^n)$. As stated, this fails whenever $\zeta$ is not a primitive $n$-th root of unity (for instance, $\zeta = 1$, $n = 2$, $f(z) = z$, or $\zeta = -1$, $n = 4$, $f(z) = z^2$), as well as for $n = 0$ ($\zeta = 1$, $f = \mathrm{id}$).
   - **Lean Counterexamples & Repair**:
     - Counterexamples: `Papers.arxiv_2412_19778.not_exists_factor_pow_of_pow_eq_one_zero`, `Papers.arxiv_2412_19778.not_exists_factor_pow_of_pow_eq_one_two`, and `Papers.arxiv_2412_19778.not_exists_factor_pow_of_pow_eq_one_four` in `Papers/arxiv_2412_19778/FermatHypersurfaces.lean`.
     - Repaired statement: `Papers.arxiv_2412_19778.exists_factor_pow_iff_of_isPrimitiveRoot`, which assumes `1 ≤ n` and `IsPrimitiveRoot ζ n` and establishes the equivalence `(∀ z, f (ζ * z) = f z) ↔ ∃ g, ∀ z, f z = g (z ^ n)`.

2. **Dwork Family Gradient Norm-Squared Formula (`body.tex:477-479`, Section 4.3)**
   - **Discrepancy**: For $Q_n(Z) = \sum_{i=0}^n Z_i^{n+1} - (n+1)\psi \prod_{i=0}^n Z_i$, the displayed formula prints
     $$\norm{\nabla Q_n}^2 = (n+1)^2 \sum_i \abs{Z_i^n - \psi \prod_{j \neq i} Z_j^2},$$
     with $Z_j^2$ inside the product and without squaring each absolute value. Differentiating $\prod_{j=0}^n Z_j$ with respect to $Z_i$ yields $\prod_{j \neq i} Z_j$ (first power), and $\norm{\nabla Q_n}^2$ sums the squared moduli $\abs{\partial Q_n / \partial Z_i}^2$.
   - **Lean Counterexample & Repair**:
     - Counterexample: `Papers.arxiv_2412_19778.not_dworkPoly_gradNormSq_paper_formula` in `Papers/arxiv_2412_19778/FermatHypersurfaces.lean`.
     - Repaired identity: `Papers.arxiv_2412_19778.dworkPoly_gradNormSq`, proving
       $$\sum_{i=0}^n \norm{\frac{\partial Q_n}{\partial Z_i}(Z)}^2 = (n+1)^2 \sum_{i=0}^n \norm{Z_i^n - \psi \prod_{j \neq i} Z_j}^2.$$

3. **Missing Jacobian Prefactor `1/9` in the Complex Torus Flat Kähler Potential (`body.tex:498-509`, Proposition 5.1)**
   - **Discrepancy**: On the chart $Z_1 = 1$, $x = Z_2 / Z_1$, $Z_3 = -(1 + x^3)^{1/3}$ of $Z_1^3 + Z_2^3 + Z_3^3 = 0$, Proposition 5.1 writes $\Omega(x) = e^{-2\pi i/3}(1 + x^3)^{-2/3}$ and $K_\flat(x, \bar{x}) = \abs{\operatorname{Beta}(-x^3; 1/3, 1/3)}^2$. Because $\frac{d}{dx}\operatorname{Beta}(-x^3; 1/3, 1/3) = -3 (1 + x^3)^{-2/3}$, taking $\partial_x \overline{\partial_x} \abs{\operatorname{Beta}(-x^3; 1/3, 1/3)}^2$ produces $9 \abs{\Omega(x)}^2$ rather than $\abs{\Omega(x)}^2$; the potential solving $\partial_x \overline{\partial_x} K_\flat(x) = \abs{\Omega(x)}^2$ carries the prefactor $1/9 = \abs{-1/3}^2$.
   - **Lean Counterexamples & Repair**:
     - Counterexample & unscaled computation: `Papers.arxiv_2412_19778.not_flat_kahler_torus_unscaled` and `Papers.arxiv_2412_19778.flat_kahler_torus_unscaled_wirtDel` in `Papers/arxiv_2412_19778/TorusFlatPotential.lean` (showing $\partial_x \overline{\partial_x} \norm{\operatorname{Beta}(-x^3; 1/3, 1/3)}^2 = 9 \norm{\Omega(x)}^2 \neq \norm{\Omega(x)}^2$ at $x_0 = -2^{-1/3}$).
     - Repaired potential and theorem: `Papers.arxiv_2412_19778.torusFlatPotential` ($K_\flat(x) = \frac{1}{9}\norm{\operatorname{Beta}(-x^3; 1/3, 1/3)}^2$) and `Papers.arxiv_2412_19778.flat_kahler_torus_potential`.

4. **Exponent Typo in Cross-Dimensional Fermat Power Scaling (`body.tex:654-656`, Section 6)**
   - **Discrepancy**: Line 654 states that a point $(Z_0, \dots, Z_{a+1})$ on the $a$-dimensional Fermat hypersurface maps to $(Z_0^{a/b}, \dots, Z_{a+1}^{a/b}, 0, \dots, 0)$ on the $b$-dimensional Fermat hypersurface ($b > a$). Because the defining polynomial of the $d$-dimensional Fermat hypersurface has degree $d + 2$, homogeneity requires the exponent $(a + 2)/(b + 2)$ rather than $a/b$ (which agrees with the paper's own example $3/4 = (1+2)/(2+2)$ for $a = 1, b = 2$ on line 656).
   - **Lean Counterexample & Repair**:
     - Counterexample: `Papers.arxiv_2412_19778.not_fermat_power_embedding_paper_exponent` in `Papers/arxiv_2412_19778/ExtrinsicSymmetries.lean` (showing at $a = 1, b = 2$, $Z = (1, -1, 0)$ lies on the Fermat torus while $(W_0, W_1, W_2, 0)$ with $W_k^2 = Z_k$ never lies on the Fermat K3 surface).
     - Repaired embedding: `Papers.arxiv_2412_19778.fermat_power_embedding`, proving that raising coordinates to powers $w_i$ with $w_i^{b+2} = Z_i^{a+2}$ maps `fermatHypersurface (a + 1)` into `fermatHypersurface (b + 1)`.

5. **Coefficient $\alpha$ vs. $\sqrt{\alpha}$ in Proposition 6.7 (`body.tex:761-764`)**
   - **Discrepancy**: Proposition 6.7 states that $\phi = \sqrt{\alpha s_2}$ yields the metric $\left(\frac{1}{2\pi} - \frac{\sqrt{2}}{4}\alpha\right) I$ at a pseudo-origin, and deduces $\alpha = \sqrt{2}\left(\frac{1}{\pi} - 2\lambda\right)$. However, $\sqrt{\alpha s_2} = \sqrt{\alpha}\sqrt{s_2}$ is homogeneous of degree $1/2$ in $\alpha$, so its pulled-back Wirtinger Hessian at a pseudo-origin is $\left(\frac{1}{2\pi} - \frac{\sqrt{2\alpha}}{4}\right) I$ (matching the paper's subsequent formula $\phi = \left(\frac{1}{\pi} - 2\lambda\right)\sqrt{2 s_2}$ on line 766, which corresponds to $\sqrt{\alpha} = \sqrt{2}(\frac{1}{\pi} - 2\lambda)$, i.e., $\alpha = 2(\frac{1}{\pi} - 2\lambda)^2$).
   - **Lean Counterexample & Repair**:
     - Counterexample: `Papers.arxiv_2412_19778.not_zero_param_fit_unrooted_alpha` in `Papers/arxiv_2412_19778/PseudoOriginMetrics.lean`.
     - Repaired theorems: `Papers.arxiv_2412_19778.pullback_sqrt_alpha_s2_metric`, `Papers.arxiv_2412_19778.pullback_const_sqrt_s2_metric`, `Papers.arxiv_2412_19778.zero_param_fit_coeff_iff`, `Papers.arxiv_2412_19778.zero_param_fit_alpha_iff`, `Papers.arxiv_2412_19778.zero_param_fit_coeff_metric_iff`, and `Papers.arxiv_2412_19778.zero_param_fit_monge_ampere_iff`.

6. **Sign and Exponent Misprints in the Proof of Lemma A.3 (`appendix.tex:44,59`)**
   - **Discrepancy**: While the statement of Lemma A.3 (`appendix.tex:20-24`) is exact, two intermediate display lines in its proof contain typographical misprints:
     - Line 44 prints $J^\dag \left(I + \frac{u_{1:n-1} u_{1:n-1}^\dag}{\abs{u_n}^2 + u_{1:n-1}^\dag u_{1:n-1}}\right) J$ with a $+$ sign instead of a $-$ sign before the rank-one term (line 45 immediately gives the right-hand side $I - \frac{u_{1:n} u_{1:n}^\dag}{\norm{u_{1:n}}^2}$ corresponding to the $-$ sign).
     - Line 59 prints $(1 + \norm{z}^2)^{n-1}$ in the denominator instead of $(1 + \norm{z}^2)^n$ (lines 58 and 60 have $(1 + \norm{z}^2)^n$).
   - **Lean Counterexample & Repair**:
     - Counterexample: `Papers.arxiv_2412_19778.not_pullbacked_fs_det_proof_typos` in `Papers/arxiv_2412_19778/FubiniStudyPullback.lean`.
     - Repaired proofs: `Papers.arxiv_2412_19778.conjTranspose_mul_inv_mul_hypersurfacePullbackJacobian` and `Papers.arxiv_2412_19778.pullbacked_fs_det`.

7. **Index Shift in the Zeroth Spectral Power-Sum Constant (`body.tex:190`, Section 3.2)**
   - **Discrepancy**: In defining the spectral power-sum invariants $s_k = \sum_i \lambda_i^k$ on $\mathbb{P}^n$ (which has $n + 1$ homogeneous coordinates $Z_0, \dots, Z_n$ and $n + 1$ eigenvalues $\lambda_0, \dots, \lambda_n$ of the spectral matrix $Z Z^\dag / \norm{Z}^2$), `body.tex:190` prints $s_0 = n$. Because there are $n + 1$ coordinates and $\lambda_i^0 = 1$ for each $i$, the actual value is $s_0 = n + 1$.
   - **Lean Counterexample & Exact Identity**:
     - Counterexample: `Papers.arxiv_2412_19778.not_projPowerSum_zero_eq_n` in `Papers/arxiv_2412_19778/FermatHypersurfaces.lean`.
     - Exact identity: `Papers.arxiv_2412_19778.projPowerSum_zero` (`projPowerSum n 0 p = n + 1`).
