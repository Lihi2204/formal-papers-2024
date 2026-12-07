# Dual Somos-5 Sequences and Shadows (`arXiv:2409.00406v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of J. W. E. Harrow and A. N. W. Hone, *Casting more light in the shadows: dual Somos-5 sequences* (`arXiv:2409.00406v1`, `S5shadows.tex`).

## Formalization Notes

This section records the seven minor typographical and formula discrepancies encountered in the compiled LaTeX source `S5shadows.tex` (`arXiv:2409.00406v1`), together with the repaired Lean 4 formulations and the compiling counterexample theorems verified under standard Lean axioms in `Papers/arxiv_2409_00406/ErrataCounterexamples.lean`. All seven discrepancies are local and cleanly repairable without affecting the main theorems of the paper.

### 1. Extraneous degree-4 term in $D_n$ (Eqs. (2.16) and (2.22), `S5shadows.tex:353`)

- **Compiled source**: `S5shadows.tex:353` (`arXiv:2409.00406v1`) prints
  $$D_n = \alpha^{(1)}\left(x_{n+1}^2 x_{n+2}^2 x_{n+4} + x_n x_{n+2}^2 x_{n+4} + x_n x_{n+2}^2 x_{n+3}^2\right) + \beta^{(1)} x_{n+1} x_{n+2}^3 x_{n+3}.$$
- **Note**: When taking the $\varepsilon^1$ component of the degree-5 invariant numerator in Eq. (2.5) (`S5shadows.tex:270`) under $\alpha = \alpha^{(0)} + \alpha^{(1)}\varepsilon$, only the two $\alpha$-terms $x_{n+1}^2 x_{n+2}^2 x_{n+4}$ and $x_n x_{n+2}^2 x_{n+3}^2$ carry $\alpha^{(1)}$. The printed middle summand $\alpha^{(1)} x_n x_{n+2}^2 x_{n+4}$ has total degree 4 in $x$, violating degree-5 scaling homogeneity whenever $\alpha^{(1)} \neq 0$ and producing $J^{(1)} = 6$ instead of $J^{(1)} = 4$ on the Ovsienko–Tabachnikov Example 5.5 sequence ($\alpha = 1 + 2\varepsilon$, $\beta = 1$, $X_0 = \dots = X_4 = 1$).
- **Amended formulation and verification**: `Papers.arxiv_2409_00406.dualJ1NumD` and `Papers.arxiv_2409_00406.dualJ1` (`DualSomosBasic.lean`) omit the extraneous degree-4 term, matching `somos5InvariantJ_dualNumber`. The counterexample against `printedDualJ1NumD` and `printedDualJ1` is proved in `Papers.arxiv_2409_00406.erratum_353_printedDualJ1_counterexample` (`ErrataCounterexamples.lean`).

### 2. Missing square on $\tilde{\lambda}$ in $g_2$ (Eq. (3.3) in Theorem 3.1, `S5shadows.tex:398`)

- **Compiled source**: `S5shadows.tex:398` (`arXiv:2409.00406v1`) prints
  $$g_2 = 12\tilde{\lambda} - 2J.$$
- **Note**: On the Weierstrass curve $\mathrm{y}^2 = 4\mathrm{x}^3 - g_2\mathrm{x} - g_3$, the elliptic invariant equation (3.8) evaluates to $J = 6\wp(\kappa)^2 - g_2 / 2 = 6\tilde{\lambda}^2 - g_2 / 2$, so $g_2$ must contain $\tilde{\lambda}^2$ rather than $\tilde{\lambda}$. For the classical Somos-5 sequence (`baseSomos5Seq`, $J = 5$, $\alpha = \beta = 1$), $\tilde{\lambda}^2 = 841/864$ and $g_2 = 121/72$, whereas $12\tilde{\lambda} - 2J = 121/72$ would force $\tilde{\lambda} = 841/864$, contradicting $\tilde{\lambda}^2 = 841/864$.
- **Amended formulation and verification**: `Papers.arxiv_2409_00406.weierstrassG2_eq_of_invariant` (`AnalyticSigma.lean`) and `Papers.arxiv_2409_00406.exists_analyticSomos5Seq_of_isSomos5` (`AnalyticSigmaIVP.lean`) establish $g_2 = 12\tilde{\lambda}^2 - 2J$. The counterexample on every Weierstrass sigma uniformization of `baseSomos5Seq` is proved in `Papers.arxiv_2409_00406.erratum_398_weierstrassG2_counterexample` (`ErrataCounterexamples.lean`).

### 3. Shifted ratio index in Lemma 4.3 (Eqs. (4.8)–(4.9), `S5shadows.tex:649`)

- **Compiled source**: `S5shadows.tex:649` (`arXiv:2409.00406v1`) states $\bar{y}_n^{(iv)} = x_n \sum_{j=0}^{n-1} w_j$ "for $w_n = \frac{x_n x_{n+3}}{x_{n+1} x_{n+2}}$".
- **Note**: As used in Eq. (4.7) (`S5shadows.tex:633`) and Corollary 4.4 (Eq. (4.10), `S5shadows.tex:668`), the ratio entering $\sum_{j=0}^{n-1} w_j$ is the unshifted ratio (3.6), $w_j = \frac{x_{j+2} x_{j-1}}{x_{j+1} x_j}$ (shifted by $1$ relative to Eq. (5.3) in Section 5). Using the Section 5 shifted ratio $x_n x_{n+3}/(x_{n+1} x_{n+2})$ on `baseSomos5Seq` yields $y_1 = 1 \neq 2$ (violating Table 1 and Corollary 4.4 at $n = 0$) and $y_5 = 38/3$ (failing the linearized Somos-5 recurrence at $n = 0$).
- **Amended formulation and verification**: `Papers.arxiv_2409_00406.shadowY4Bar` (`ShadowsBasic.lean`) sums `volterraSub x j`, satisfying `shadowY4Bar_step` (Eq. (4.10)), `isLinearizedShadow_shadowY4Bar`, and `shadowY4Bar_table`. The counterexample for the shifted ratio is proved in `Papers.arxiv_2409_00406.erratum_649_shifted_w_counterexample` (`ErrataCounterexamples.lean`).

### 4. Alternating Laplace signs in Theorem 4.5 (`S5shadows.tex:795–807`)

- **Compiled source**: `S5shadows.tex:801–806` (`arXiv:2409.00406v1`) prints the column vector
  $$(d(ii,iii,iv),\; d(i,iii,iv),\; d(i,ii,iv),\; d(i,ii,iii))^T$$
  without alternating signs in Cramer's rule for $\delta_n = (\delta_n^{(i)}, \delta_n^{(ii)}, \delta_n^{(iii)}, \delta_n^{(iv)})^T$.
- **Note**: Expanding the $4 \times 4$ Casoratian determinant along row 4 introduces cofactor signs $(-1)^{4+j}$, giving $(-d(ii,iii,iv),\, d(i,iii,iv),\, -d(i,ii,iv),\, d(i,ii,iii))^T$. Without the minus signs in rows 1 and 3, multiplying the Casoratian matrix in `S5shadows.tex:820–827` by the printed vector on the Example 4.6 kernel basis ($y^{(i)}, y^{(ii)}, y^{(iii)}, \bar{y}^{(iv)}$ at $n = 0$) produces $(-4, -12, -12, -22)^T$ instead of $(0, 0, 0, -2)^T$.
- **Amended formulation and verification**: `Papers.arxiv_2409_00406.vopCofactorVec` and `Papers.arxiv_2409_00406.vopDelta` (`ShadowsVop.lean`) include the alternating signs, satisfying `shadowCasoratian_mulVec_vopCofactorVec`, `shadowCasoratian_mulVec_vopDelta`, and Theorem 4.5 (`isOddDualSomos5_iff_exists_vopSolution`). The counterexample for `printedVopCofactorVec` is proved in `Papers.arxiv_2409_00406.erratum_795_vopCofactorVec_counterexample` (`ErrataCounterexamples.lean`).

### 5. Arithmetic slips in Table 1 for $y_9^{(v)}, y_{10}^{(v)}$ (Example 4.6, `S5shadows.tex:865`)

- **Compiled source**: `S5shadows.tex:865` (`arXiv:2409.00406v1`) lists `23` and `118` for $y_9^{(v)}$ and $y_{10}^{(v)}$ in Table 1.
- **Note**: With $x = \text{A006721}$, $\alpha = \beta = 1$, $y_0^{(v)} = y_1^{(v)} = y_2^{(v)} = y_3^{(v)} = 0$, $y_4^{(v)} = 1$, and $J^{(1)} = -1$, exact iteration of the linearized Somos-5 recurrence (4.1) (or Eq. (2.16)) yields $y_8^{(v)} = 17$, followed by
  $$y_9^{(v)} = 2 y_8^{(v)} + 5\cdot 1 + 11\cdot 0 + 3\cdot 2 + 5\cdot 1 - 1\cdot 37 = 33 \neq 23, \qquad y_{10}^{(v)} = 115 \neq 118.$$
- **Amended formulation and verification**: `Papers.arxiv_2409_00406.shadowY5Explicit_table` (`ShadowsTableExample.lean`) proves the exact sequence `0, 0, 0, 0, 1, 1, 2, 5, 17, 33, 115` for $0 \le n \le 10$ together with `isLinearizedShadow_shadowY5Explicit`. The discrepancy of `23, 118` against the linearized recurrence at $n = 4, 5$ is proved in `Papers.arxiv_2409_00406.erratum_865_table_shadowY5_counterexample` (`ErrataCounterexamples.lean`).

### 6. Missing square on $\tilde{\mu}$ in $c_2$ (`S5shadows.tex:903`)

- **Compiled source**: `S5shadows.tex:903` (`arXiv:2409.00406v1`) prints
  $$c_2 = 4\alpha + \frac{c_1^2}{4} = 4\alpha + J^2 = 12\tilde{\mu}\tilde{\lambda}.$$
- **Note**: By Eq. (3.4) (`S5shadows.tex:402`), $\tilde{\lambda} = \frac{1}{3\tilde{\mu}^2}(\frac{J^2}{4} + \alpha)$, which rearranges to $4\alpha + J^2 = 12\tilde{\mu}^2\tilde{\lambda}$ with $\tilde{\mu}^2$ rather than $\tilde{\mu}$. Along `baseSomos5Seq` ($J = 5$, $\alpha = 1$, $\tilde{\mu}^4 = 6$), $12\tilde{\mu}\tilde{\lambda} = 4\alpha + J^2$ would force $\tilde{\mu} = 1$, contradicting $\tilde{\mu}^4 = 6$.
- **Amended formulation and verification**: `Papers.arxiv_2409_00406.hankelParam_c2_eq` (`HankelFormulae.lean`) proves $c_2 = 4\alpha + J^2 = 12\tilde{\mu}^2\tilde{\lambda}$. The counterexample on every Weierstrass sigma uniformization of `baseSomos5Seq` is proved in `Papers.arxiv_2409_00406.erratum_903_hankelParam_c2_counterexample` (`ErrataCounterexamples.lean`).

### 7. Intermediate value $J^{(1)} = 6$ in Example 5.5 (`S5shadows.tex:1050`)

- **Compiled source**: `S5shadows.tex:1050` (`arXiv:2409.00406v1`) writes for $\alpha = 1 + 2\varepsilon$, $\beta = 1$, $x_0 = \dots = x_4 = 1$, $y_0 = \dots = y_4 = 0$: "we can find $J^{(1)} = 6$ from (2.16) and thus, via (5.19), $k_1^{(1)} = 4, k_2^{(1)} = -4$."
- **Note**: Evaluating the printed formula in Eq. (2.16) with the extraneous $\alpha^{(1)}$ term from `S5shadows.tex:353` gave $J^{(1)} = 6$, which via Eq. (5.19) ($k_1^{(1)} = J^{(1)} - 2 y_4$) would yield $k_1^{(1)} = 6 \neq 4$ and $\Delta_3 = 3 + 8\varepsilon \neq 3 + 6\varepsilon$. The exact odd invariant is $J^{(1)} = 4$, which via Eq. (5.19) gives the coefficients $k_1^{(1)} = 4$, $k_2^{(1)} = -4$ actually used in the remainder of Example 5.5 (`S5shadows.tex:1052–1070`).
- **Amended formulation and verification**: `Papers.arxiv_2409_00406.ovsienkoExampleSeq_invariantJ`, `Papers.arxiv_2409_00406.ovsienkoHankelDet_values`, and `Papers.arxiv_2409_00406.ovsienkoHankelDet_eq_ovsienkoExampleSeq` (`DualHankelExamples.lean`) prove $J^{(1)} = 4$, $k_1 = 3 + 4\varepsilon$, $k_2 = -3 - 4\varepsilon$, and $\Delta_n = X_{n+3}$ for all $n \ge -2$. The counterexample demonstrating the inconsistency of $J^{(1)} = 6$ is proved in `Papers.arxiv_2409_00406.erratum_1050_ovsienkoExample_J1_counterexample` (`ErrataCounterexamples.lean`).

## Source & Attribution

- **Title**: *Casting more light in the shadows: dual Somos-5 sequences*
- **Author(s)**: J. W. E. Harrow, A. N. W. Hone
- **Copyright**: Copyright © 2024 J. W. E. Harrow, A. N. W. Hone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.00406 (`arXiv:2409.00406v1`); arXiv nlin.SI (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations live in `namespace Papers.arxiv_2409_00406`.
- **Coverage**: All compiled mathematical definitions, theorems, propositions, lemmas, corollaries, examples, remarks, and phase-orbit initial/conserved evaluations for Figures 1 and 2 (`phasev1.jpg`, `phasev2.jpg`) in Sections 1–6 of `S5shadows.tex` (`arXiv:2409.00406v1`) are formalized. Seven minor local formula/table discrepancies in `S5shadows.tex` are repaired and proved with explicit intended-domain counterexamples in `Papers/arxiv_2409_00406/ErrataCounterexamples.lean` and documented in `## Formalization Notes`. (Section 7 is prose concluding remarks and references.)

## Module Map

- `Papers/arxiv_2409_00406.lean`: Root export module importing all 20 submodules.
- `Papers/arxiv_2409_00406/DualSomosBasic.lean`: Sections 1–2 Somos-5 and dual Somos-5 recurrences, Ovsienko–Tabachnikov specializations, 2-invariant $K_n$, conserved quantities $I, J$ and dual expansions $I^{(0)}, I^{(1)}, J^{(0)}, J^{(1)}$, dual reciprocals, scaling symmetries, and OEIS A006721 (`baseSomos5Nat`).
- `Papers/arxiv_2409_00406/LaurentProperty.lean`: Universal Laurent property over $\mathbb{Z}[\alpha, \beta, x_0^{\pm 1}, \dots, x_4^{\pm 1}]$ and $\mathrm{DualNumber}\; S$, refined even/odd Laurent integrality, and global exactness/positivity of `baseSomos5Seq`.
- `Papers/arxiv_2409_00406/AnalyticSigma.lean`: Section 3 Weierstrass sigma uniformization (`isSomos5_analyticSomos5Seq`), Riemann addition recurrence, and elliptic parameter equations (`weierstrassG2_eq_of_invariant`, `weierstrassG3_eq_weierstrassP`, `sigmaAlpha_eq_weierstrassP`, `sigmaBeta_add_sigmaAlpha_mul_eq_pow_four`).
- `Papers/arxiv_2409_00406/WeierstrassSigmaAnalytic.lean`: Joint complex analyticity of $\sigma(z; g_2, g_3)$ on $\{g_2^3 - 27 g_3^2 \neq 0\}$ via the Ramanujan modular Jacobian, first-order dual-number evaluation `sigmaDual`, and `sigmaDual_riemann_addition`.
- `Papers/arxiv_2409_00406/AnalyticSigmaIVP.lean`: Frobenius–Stickelberger zeta identities, Eq. (4.7), invariant evaluation `somos5InvariantJ_analyticSomos5Seq`, and the full initial value problem inverse of Theorem 3.1 (`exists_analyticSomos5Seq_of_isSomos5`, `exists_analyticSomos5Seq_baseSomos5Seq`).
- `Papers/arxiv_2409_00406/DualAnalyticSigma.lean`: Proposition 3.2 (`isDualSomos5_dualAnalyticSomos5Seq`) and logarithmic-derivative $\varepsilon^0/\varepsilon^1$ expansions (`dualAnalyticSomos5Seq_fst_eq`, `dualAnalyticSomos5Seq_snd_eq`).
- `Papers/arxiv_2409_00406/ShadowsBasic.lean`: Section 4 scaling shadows $y^{(i)}, y^{(ii)}, y^{(iii)}$, Example 4.2, bidirectional integer prefix sums, and the algebraic fourth shadow $\bar{y}^{(iv)}$ (Lemma 4.3 & Corollary 4.4 `shadowY4Bar_step`, `isLinearizedShadow_shadowY4Bar`).
- `Papers/arxiv_2409_00406/ShadowsOperators.lean`: Fourth-order linearized operators $L_n$ and $\tilde{L}_n$, coefficient relations (Eq. (4.17)), operator factorization, and kernel membership for $y^{(i)}, y^{(ii)}, y^{(iii)}, \bar{y}^{(iv)}$.
- `Papers/arxiv_2409_00406/ShadowsVop.lean`: Theorem 4.5 discrete variation of parameters (`isOddDualSomos5_vopSolution`, `existsUnique_vopSolution_of_isOddDualSomos5`, `isOddDualSomos5_iff_exists_vopSolution`).
- `Papers/arxiv_2409_00406/ShadowsTableExample.lean`: Example 4.6 explicit fifth shadow `shadowY5Explicit`, Table 1 values ($0 \le n \le 10$), $\mathbb{Q}/\mathbb{C}$-linear independence, and non-spanning over $\mathbb{Z}$.
- `Papers/arxiv_2409_00406/HankelFormulae.lean`: Section 5 Hankel moments `hankelMoment`, determinants `hankelDetSeq`, shifted ratio $w_n$ (`somos5RatioW`), parameter identities (`hankelParam_c1_eq`, `hankelParam_c2_eq`), and Proposition 5.2 (`hankelDetSeq_prop_hankg1`) via Stieltjes–Dyck LDU factorization.
- `Papers/arxiv_2409_00406/DualHankelExamples.lean`: Example 5.1 (`example_cpxs5h_hankelDetSeq`), Proposition 5.3 (`dual_hankelDetSeq_somos5`, `dual_hankelDetSeq_invariantJ_fst_snd`), explicit `dualK1`/`dualK2`, Example 5.4 (`shadowYvHankelDet_eq_shadowYvSeq`), and Example 5.5 with $B = 1 + \varepsilon$ scaling (`ovsienkoHankelDet_eq_ovsienkoExampleSeq`, `ovsienkoRescaledSeq_somos5`).
- `Papers/arxiv_2409_00406/DualQRTBiHamiltonian.lean`: Section 6 planar QRT map `somos5QRTMap`, Volterra substitution `volterraSub`, shadow ratio $v_n$ (`dualShadowV`), 4D dual QRT map `dualQRTMap4D`, and Remark 6.1 noncommutative Duzhin–Kontsevich ODE symmetry (`duzhinKontsevich_inner_derivation_symmetry`, `duzhinKontsevich_noncomm_witness`).
- `Papers/arxiv_2409_00406/DualQRTPlanar.lean`: Planar log-canonical 2-form $\omega = (\mathrm{d}w_1 \wedge \mathrm{d}w_2)/(w_1 w_2)$, closedness, and pullback invariance under `qrtMap2D`.
- `Papers/arxiv_2409_00406/DualQRTForms.lean`: Extended 4D 2-forms $\omega^{(0)}, \omega^{(1)}$, symplectic pencil $\omega_\zeta$, closedness, and pullback invariance under `dualQRTMap4D`.
- `Papers/arxiv_2409_00406/DualQRTBrackets.lean`: Inverse Poisson bivector matrix pencil $P_\zeta$, nondegeneracy $\det \Omega_\zeta \neq 0$, Poisson bracket pencil $\{f, g\}_\zeta$, skew-symmetry, Leibniz, Jacobi identity, and invariance under `dualQRTMap4D`.
- `Papers/arxiv_2409_00406/DualQRTPoisson.lean`: Theorem 6.2 4D first integrals $J^{(0)}, J^{(1)}$, involution $\{J^{(0)}, J^{(1)}\}_\zeta = 0$, gradient linear independence, and bundled 4D Liouville integrability (`dualQRTMap4D_liouville_integrable`, `dualQRTMap4D_liouville_integrable_witness`).
- `Papers/arxiv_2409_00406/DualQRTHamiltonian.lean`: Remark 6.3 commuting Hamiltonian vector fields at $\zeta = 0$ and dual Duzhin–Kontsevich ODE identification, scaling gauge vanishing, tangent-line characterization, and Figures 1–2 initial evaluations and orbit conservation (`dualQRT_figures1_2_classical_orbit_match`).
- `Papers/arxiv_2409_00406/ShadowsAnalytic.lean`: Analytic fourth/fifth shadows `shadowY4Analytic`, `shadowY5Analytic`, joint holomorphy of $\wp(z; g_2, g_3)$ and modular branch $\kappa(J)$, Lemma 4.1 (`linearIndependent_analyticShadows`, `exists_analyticShadows_baseSomos5Seq`), and QRT tangent/transverse bridge (`analyticShadows_qrt_tangent_transverse_bridge`).
- `Papers/arxiv_2409_00406/ErrataCounterexamples.lean`: Explicit intended-domain counterexamples and sharp amended identities for all 7 source discrepancies.

## Statement Correspondence

| Source item (`S5shadows.tex`) | Lean declaration(s) |
|:--- |:--- |
| Sec. 1–2 recurrences, $K_n$, $I, J$, dual expansions, reciprocals, scalings (Eqs. (1.4), (2.1), (2.4)–(2.8), (2.12), (2.16), (2.23), (5.7)) | `IsSomos5`, `IsDualSomos5`, `IsDualSomos5Ovsienko1`, `IsDualSomos5Ovsienko2`, `isDualSomos5_iff`, `twoInvariant_add_two`, `somos5InvariantI_add_one`, `somos5InvariantJ_add_one`, `somos5InvariantJ_dualNumber`, `somos5InvariantI_dualNumber`, `dualReciprocal_eq`, `isSomos5_scaleParityShift`, `baseSomos5Nat` |
| Sec. 1–2 Laurent phenomenon & integrality | `universalSomos5Seq`, `isSomos5_universalSomos5Seq`, `somos5_eq_universalSomos5Seq_eval`, `dualSomos5_eq_eval`, `dualSomos5_fst_snd_eq_even_odd_laurent`, `isSomos5_baseSomos5Seq`, `existsUnique_isDualSomos5Ovsienko1_int`, `existsUnique_isDualSomos5Ovsienko2_int` |
| Theorem 3.1 | `isSomos5_analyticSomos5Seq`, `weierstrassG2_eq_of_invariant`, `weierstrassG3_eq_weierstrassP`, `sigmaAlpha_eq_weierstrassP`, `sigmaBeta_add_sigmaAlpha_mul_eq_pow_four`, `exists_analyticSomos5Seq_of_isSomos5`, `exists_analyticSomos5Seq_baseSomos5Seq` |
| Proposition 3.2 | `analyticAt_weierstrassSigmaInvariants`, `sigmaDual_riemann_addition`, `isDualSomos5_dualAnalyticSomos5Seq`, `dualAnalyticSomos5Seq_fst_eq`, `dualAnalyticSomos5Seq_snd_eq` |
| Lemma 4.1 | `isLinearizedShadow_shadowY1`, `isLinearizedShadow_shadowY2`, `isLinearizedShadow_shadowY3`, `isLinearizedShadow_shadowY4Analytic`, `isLinearizedShadow_shadowY5Analytic`, `linearIndependent_analyticShadows`, `exists_analyticShadows_baseSomos5Seq` |
| Example 4.2 ($y_n^{(iii)} = n x_n$) | `shadowY3_linearized_identity`, `isLinearizedShadow_shadowY3` |
| Volterra–Weierstrass zeta identity (Eq. (4.7)) | `volterraSub_analyticSomos5Seq_eq_sigma`, `volterraSub_analyticSomos5Seq_eq_weierstrassZeta` |
| Lemma 4.3 (Eq. (4.8)) & Corollary 4.4 (Eq. (4.10)) | `shadowY4Bar`, `shadowY4Bar_analyticSomos5Seq_eq`, `shadowY4Bar_step`, `isLinearizedShadow_shadowY4Bar` |
| Operators $L_n, \tilde{L}_n$ (Eqs. (4.13)–(4.14), (4.17)) | `shadowOpL`, `shadowOpLTilde`, `shadowOpL_mul_eq_fiveProd_mul_shadowOpLTilde`, `dualJ1CoeffC_two_eq`, `dualJ1CoeffC_three_eq`, `dualJ1CoeffC_four_eq`, `shadowOpL_shadowY1`, `shadowOpL_shadowY2`, `shadowOpL_shadowY3`, `shadowOpL_shadowY4Bar` |
| Theorem 4.5 (Variation of parameters) | `vopCofactorVec`, `vopSolution`, `isOddDualSomos5_vopSolution`, `existsUnique_vopSolution_of_isOddDualSomos5`, `isOddDualSomos5_iff_exists_vopSolution` |
| Example 4.6 & Table 1 | `shadowY5Explicit`, `dualJ1_shadowY5Explicit`, `baseSomos5Seq_table`, `shadowY1_table`, `shadowY2_table`, `shadowY3_table`, `shadowY4Bar_table`, `shadowY5Explicit_table`, `exampleShadowSeqQ_standardBasis`, `linearIndependent_exampleShadowSeqC`, `not_mem_span_int_exampleShadowInit` |
| Example 5.1 | `example_cpxs5h_params`, `example_cpxs5h_moments`, `example_cpxs5h_hankelDetSeq` |
| Proposition 5.2 | `hankelDetSeq_somos5`, `hankelDetSeq_somos5InvariantJ`, `hankelDetSeq_prop_hankg1` |
| Proposition 5.3 (Eq. (5.10)) & $k_1, k_2$ formulas (Eqs. (5.15)–(5.19)) | `dual_hankelParam_alpha_fst_snd`, `dual_hankelParam_beta_fst_snd`, `dual_hankelDetSeq_invariantJ_fst_snd`, `dual_hankelDetSeq_somos5`, `dualK1_fst_snd_div`, `dualK2_fst_snd_div` |
| Example 5.4 ($y^{(v)}_n$ via dual Hankel) | `shadowYvExample_params`, `shadowYvHankelMoment_values`, `shadowYvHankelDet_values`, `shadowYvHankelDet_eq_shadowYvSeq` |
| Example 5.5 (Ovsienko–Tabachnikov & $B = 1 + \varepsilon$) | `ovsienkoExampleSeq_invariantJ`, `ovsienkoHankelMoment_values`, `ovsienkoHankelDet_values`, `ovsienkoHankelDet_eq_ovsienkoExampleSeq`, `ovsienkoRescaledSeq_somos5`, `ovsienkoRescaledSeq_values` |
| Sec. 6 planar QRT map, dual substitution, and 4D dual QRT map | `qrtInvariantJ_somos5QRTMap`, `qrtSymplecticForm2D_pullback_qrtMap2D`, `volterraSub_orbit_eq_somos5QRTMap`, `somos5QRTMap_dualNumber_eq_dualQRTMap4D` |
| Remark 6.1 (noncommutative Duzhin–Kontsevich flow) | `duzhinKontsevich_leibniz`, `duzhinKontsevich_inner_derivation_symmetry`, `duzhinKontsevich_noncomm_witness` |
| Theorem 6.2 (bi-Hamiltonian Poisson pencil and Liouville integrability) | `extDeriv_dualSymplecticPencil`, `dualSymplecticPencil_pullback_dualQRTMap4D`, `det_dualSymplecticMatrix_ne_zero`, `dualPoissonBracket_jacobi`, `dualPoissonBracket_comp_dualQRTMap4D`, `dualPoissonBracket_dualQRTInvariant`, `dualQRTMap4D_liouville_integrable`, `dualQRTMap4D_liouville_integrable_witness` |
| Remark 6.3, tangent-line characterization, and Figures 1–2 (shadow orbits) | `dualHamVec_zero_dualQRTInvariantJ1_eq_neg_duzhinKontsevichFlow`, `lieBracket_dualHamVec_dualQRTInvariant_pencil`, `dualShadowV_scaling_linear_comb`, `dualShadowV_shadowY4Bar_tangent`, `dualQRT_figures1_2_classical_orbit_match`, `analyticShadows_qrt_tangent_transverse_bridge` |
