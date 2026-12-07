# Pseudo generalized Ricci-recurrent spacetimes with certain applications to modified gravity (`arXiv:2406.16113v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### Formalization Formalization notes and Statement Discrepancies (`arXiv:2406.16113v1`)

The following mathematical discrepancies were identified in compiled source `re_revised_Pseudo_generalized_Ricci-recurrent_spacetimes.tex` (`arXiv:2406.16113v1`) during formalization under standard Lean axioms. Every entry cites the compiled source location, the compiling Lean counterexample on genuine manifold or real-scalar carriers, and the amended statement.

### 1. Section 2: Example of a $P(GR_4)$ Spacetime (eqs. 2.1–2.14, lines 149–242)

- **Source statement (`re_revised_Pseudo_generalized_Ricci-recurrent_spacetimes.tex:151–241`)**: Defines a metric (2.1) $ds^2 = (dy^1)^2 + (y^1)^2 (dy^2)^2 + (y^2)^2 (dy^3)^2 - (dy^4)^2$ on $\mathbb{R}^4$ with structure tensor $\mathcal{D}_{12} = (y^1)^{-2}(y^2)^{-2}$ and $\mathcal{D}_{ij} = 0$ otherwise (eq. 2.10), reporting $(\nabla_1 \mathrm{Ric})_{12} = (y^1)^{-2}(y^2)^{-1}$ (eq. 2.6) and claiming that "The other cases hold trivially" so $(\mathbb{R}^4, g)$ satisfies eqs. (1.7)–(1.8).
- **Discrepancies**:
  1. **Metric degeneracy on coordinate hyperplanes**: Eq. (2.1) is degenerate wherever $y^1 = 0$ or $y^2 = 0$, so it is not globally Lorentzian on $\mathbb{R}^4$ (it restricts to a smooth Lorentzian metric on the open domain $\{y \in \mathbb{R}^4 \mid y^1 > 0,\, y^2 > 0\}$).
  2. **Asymmetry of $\mathcal{D}$**: Eq. (2.10) sets $\mathcal{D}_{12} \neq 0 = \mathcal{D}_{21}$, violating $\mathcal{D}_{lk} = \mathcal{D}_{kl}$ of eq. (1.8).
  3. **Covariant derivative of the Ricci tensor and eq. (1.7) failure**: On the nondegenerate locus at $(y^1, y^2, y^3, y^4) = (1, 1, 1, 0)$:
     - Eq. (2.6) omits the Christoffel correction $-\Gamma^2_{12}\mathcal{R}_{12}$, giving $(\nabla_1 \mathrm{Ric})_{12} = \mp 2$ (depending on Ricci sign convention) rather than $+1$.
     - Component $(2, 2, 2)$ (0-indexed `(1, 1, 1)`) yields $(\nabla_2 \mathrm{Ric})_{22} = \pm 2 \neq (y^1)^3 = 1$, and component $(2, 3, 3)$ (0-indexed `(1, 2, 2)`) yields $(\nabla_2 \mathrm{Ric})_{33} = 0 \neq y^1 (y^2)^2 = 1$, contradicting both "The other cases hold trivially" and eq. (1.7) under either Ricci sign convention.
- **Lean verification & repair**:
  - Disproofs in [`Papers/arxiv-2406.16113/Witnesses.lean`](Papers/arxiv_2406_16113/Witnesses.lean): `sec2BilinCLM_degenerate_y0`, `sec2BilinCLM_degenerate_y1`, `sec2Metric_isLorentzianMetric`, `sec2DMatrix_not_isSymm`, `sec2_derivRicci_010`, `sec2_derivRicci_111`, `sec2_derivRicci_221`, and `sec2_not_isPseudoGenRicciRecurrent`.
  - Genuine existence witness: `deSitter_joint_witness` in [`Witnesses.lean`](Papers/arxiv_2406_16113/Witnesses.lean) constructs a 4D de Sitter GRW spacetime $\mathbb{R} \times_{e^t} \mathbb{R}^3$ satisfying all standing hypotheses of $P(GR_4)$ and GRW spacetimes.

### 2. Section 3: Eqs. (4.21)–(4.28) and Corollary 1 Items (2)–(3) (lines 308–405)

- **Source statements (`re_revised_Pseudo_generalized_Ricci-recurrent_spacetimes.tex:308–316, 365–405`)**:
  1. Eqs. (4.22)–(4.24) omit the $\varphi^2(g_{ik} u_j - g_{ij} u_k)$ contribution when commuting $\nabla_k \nabla_j u_i$, giving $u^k u^h R_{hijk} = f(g_{ij} + u_i u_j)$ ($f = u^k \varphi_k$). Eqs. (4.26)–(4.28) then compute $u^k u^h \mathcal{R}_{hk} = 3f$ and $u^k u^h \mathcal{R}_{hk} = -(\alpha - \beta)/3$, concluding $f = -(\alpha - \beta)/3$.
  2. Corollary 1 items (2)–(3) classify a $P(GR_4)$ GRW spacetime under Einstein's field equations as a dust fluid when $f_1 = f_3 + \theta(1 + 2\varphi)$ and a radiation era when $f_1 = f_3 + \theta(1 + 4\varphi)$.
- **Discrepancies**:
  1. The exact curvature identity (`pgr4_grw_riemann_u_y_z_u`) is $R(u, y, z, u) = -(u(\varphi) + \varphi^2)(g_{yz} + u_y u_z)$, and tracing against $\mathrm{Ric}(u, u) = -\theta$ gives $u(\varphi) + \varphi^2 = \theta / 3$ (`pgr4_grw_mvfderiv_phi_add_sq`), whereas $\mathrm{Ric}(u, u) = -\theta \neq -\theta/3$ unconditionally and for constant $\varphi$ (e.g., on de Sitter `deSitter_joint_witness` with $\varphi \equiv 1, \theta \equiv 3$), $u(\varphi) = 0 \neq -1 = -(\alpha - \beta)/3$. The two missing $-\varphi^2$ and $-1/3$ errors cancel in eq. (4.25), leaving Theorem 3 ($E_u = 0$, `pgr4_grw_electricWeylPart_eq_zero`) valid.
  2. By `pgr4_grw_f1_sub_f3_sub_theta_eq_zero`, $f_1 - f_3 - \theta = 0$ holds identically on every $P(GR_4)$ GRW spacetime while $\theta \neq 0$ and $\varphi \neq 0$, so the conditions of Corollary 1 items (2)–(3) are mutually inconsistent (`pgr4_grw_cor1_vacuity`) and every such spacetime under Einstein's field equations lies in the dark-energy epoch (`pgr4_grw_isDarkEnergyEpoch`, realized by `deSitter_joint_witness`).
- **Lean verification & repair**:
  - `pgr4_grw_riemann_u_y_z_u`, `pgr4_grw_mvfderiv_phi_add_sq`, `pgr4_grw_eq426_428_refutation`, `pgr4_grw_cor1`, and `pgr4_grw_cor1_vacuity` in [`Papers/arxiv-2406.16113/GRWSpacetime.lean`](Papers/arxiv_2406_16113/GRWSpacetime.lean); non-vacuity via `deSitter_joint_witness` in [`Witnesses.lean`](Papers/arxiv_2406_16113/Witnesses.lean).
  - Minor typographical note in compiled TeX: eq. (4.2) at line 253 prints $u_j$ for $u_i$ on the RHS, and eq. (c5) at line 469 prints $a_k$ for $u_k$ (formalized with the intended $u_k$ in `Defs.vorticityForm` and verified in Theorem 5).

### 3. Section 5: Theorem 6, Eqs. (10z)–(19z), Corollary 2 (21z), Remark 1 (22z), and Eqs. (5.11)–(5.12) (lines 585–716)

- **Source statements (`re_revised_Pseudo_generalized_Ricci-recurrent_spacetimes.tex:593–716`)**:
  1. Line 593 assumes $v_i$ is parallel ($\nabla_i v_j = 0$) to derive eq. (10z) $\nabla_i \nabla_j \mathcal{R} = (\mathcal{R} - 4 f_1) u_i u_j$, then eq. (14z), eqs. (17z)–(19z) (Theorem 6), eq. (21z) (Corollary 2), Remark 1 (radiation era at $\mathcal{R} = \frac{8}{3}\theta$), and eqs. (5.11)–(5.12) for the $\tanh$ model.
- **Discrepancies**:
  1. **Parallel-$v$ inconsistency**: Since $v = -\theta u^\flat$ on connected $P(GR_4)$ GRW spacetimes (`grw_pgr4_v_eq`) and $\nabla_k u_i = \varphi(g_{ki} + u_k u_i)$ with $\theta \neq 0, \varphi \neq 0$, assuming $\nabla v = 0$ yields a contradiction (`thm6_parallel_v_impossible`, proved to `False`; without $\nabla v = 0$, the domain is non-vacuously inhabited by `deSitter_joint_witness`).
  2. **Eq. (10z) omitted term**: Under $v = -f_1 u^\flat$ and $\nabla v = 0$, $\nabla_i \nabla_j \mathcal{R}$ equals $(\mathcal{R} - 4 f_1) u_i u_j + \mathcal{R} \varphi (g_{ij} + u_i u_j)$ (`grw_pgr4_hessian_R_of_v_eq_and_parallel`), omitting $+\mathcal{R}\varphi(g_{ij} + u_i u_j)$ which vanishes iff $\mathcal{R}\varphi = 0$ (`eq10z_discrepancy_iff`).
  3. **Eq. (14z) trace discrepancy**: Tracing eq. (13z) yields $(4f_1 - \mathcal{R})f'' + (8\mathcal{R}f_1 - \mathcal{R}^2 - 16f_1^2)f'''$ when $v = -f_1 u^\flat$ (`eq13z_trace_true`), giving a counterexample to eq. (14z)'s $(4f_1 - \mathcal{R})f'' - (8\mathcal{R}f_1 - \mathcal{R}^2 + 16)f'''$ (`eq14z_refutation`).
  4. **Theorem 6 eqs. (17z)–(19z)**: Eq. (17z) flips the sign of $(4\theta - \mathcal{R}) f_{\mathcal{R}}(\mathcal{R})$ and drops the $f''$ coefficient in $\sigma$; on constant-$\mathcal{R}$ connected $P(GR_4)$ GRW spacetimes without $\nabla v = 0$, the exact values are $p = -(f - 2\theta f')/(2\kappa^2)$ and $\sigma = ((6\theta - 2\mathcal{R}) f' + f)/(2\kappa^2) = -p$ (`fOfR_const_perfectFluid_true_coeffs`, `thm6_repaired_constant_R`).
  5. **Corollary 2 eq. (21z) & Remark 1 item 3**: For $f(\mathcal{R}) = \mathcal{R}$, $\sigma = (6\theta - \mathcal{R})/(2\kappa^2)$ (`cor2_true_formulas`) rather than $(3\mathcal{R} - 10\theta)/(2\kappa^2)$ (refuted at $(\mathcal{R}, \theta, \kappa) = (2, 1, 1)$ by `eq_21z_refutation` and at $(0, 1, 1)$ by `cor2_eq21z_refutation`), so the radiation era $\sigma = 3p$ occurs at $\mathcal{R} = 0$ rather than $\mathcal{R} = \frac{8}{3}\theta$ (`remark1_epochs_and_refutation`, `remark1_radiation_era_refutation`, `remark1_radiation_era_counterexample`).
  6. **Subsection 5.1 eqs. (5.11)–(5.12)**: Inherit the discrepancies of eqs. (18z)–(19z), differing from the true connected `tanhGravityModel` values by $-(32\theta^2 + 16)f'''(4\theta)$ and $-(16\theta^2 + 16)f'''(4\theta)$ (`tanhGravityModel_true_eqs`, `tanhGravityModel_paper_eqs_5_11_5_12_discrepancy`, `tanhGravityModel_paper_eqs_5_11_5_12_refutation`).
- **Lean verification & repair**: All proofs and refutations in [`Papers/arxiv-2406.16113/PerfectFluidAndFOfR.lean`](Papers/arxiv_2406_16113/PerfectFluidAndFOfR.lean) and [`Witnesses.lean`](Papers/arxiv_2406_16113/Witnesses.lean).

### 4. Section 5.2: Theorem 7 eq. (d7) (lines 779–785)

- **Source statement (`re_revised_Pseudo_generalized_Ricci-recurrent_spacetimes.tex:779–785`)**: Under constant Ricci scalar $\mathcal{R}$, Theorem 7 states $\sigma = -\frac{f'(f_1 - f_3 - \theta - \theta\varphi)}{\kappa\varphi} + \frac{f}{2\kappa}$ (eq. d7).
- **Discrepancy & repair**: Solving eqs. (d4)–(d6) yields $\sigma = +\frac{f'(f_1 - f_3 - \theta - \theta\varphi)}{\kappa\varphi} + \frac{f}{2\kappa}$ without the leading minus sign (`thm7_sigma_eq_repaired`). Eq. (d7) fails on every $P(GR_4)$ GRW spacetime with constant $\mathcal{R}$, $\kappa \neq 0$, and $f'(\mathcal{R}) \neq 0$ (`eq_d7_refutation` in [`PerfectFluidAndFOfR.lean`](Papers/arxiv_2406_16113/PerfectFluidAndFOfR.lean)) and concretely at $(f', \kappa, \varphi, f_1, f_3, \theta, f) = (1, 1, 1, 4, 1, 1, 1)$ (`eq_d7_counterexample` in [`Witnesses.lean`](Papers/arxiv_2406_16113/Witnesses.lean)).

### 5. Section 5.3: Table 1 Energy-Condition Criteria (lines 814–842)

- **Source statement (`re_revised_Pseudo_generalized_Ricci-recurrent_spacetimes.tex:814–842`)**: Table 1 lists five "Conditions of validation" claimed to govern NEC, TEC, WEC, DEC, and SEC for $(p^{eff}, \sigma^{eff})$ of eqs. (d11)–(d12).
- **Discrepancies & repair**: Every row in Table 1 fails equivalence with its defining inequality (exhibiting both false negatives and false positives):
  - **NEC**: true condition is $0 \le f_1 - f_3 - \theta$ (`subsec53_nec_iff`), independent of $\mathcal{R}$; Table 1 writes $\mathcal{R} \le f_1 - f_3 - \theta$.
  - **TEC**: true condition is $0 \le f_1 - f_3 - \theta - 4\theta\varphi + 2\varphi\mathcal{R}$ (`subsec53_tec_iff`); Table 1 has the reversed bound $\mathcal{R} \le (f_1 - f_3 - \theta - 4\theta\varphi)/\varphi$.
  - **WEC**: true condition is $0 \le f_1 - f_3 - \theta \wedge 0 \le f_1 - f_3 - \theta - \theta\varphi + \varphi\mathcal{R}/2$ (`subsec53_wec_iff`); Table 1 reverses both bounds on $\mathcal{R}$.
  - **DEC**: true condition is $0 \le f_1 - f_3 - \theta - 2\theta\varphi + \varphi\mathcal{R} \wedge 0 \le f_1 - f_3 - \theta$ (`subsec53_dec_iff`); Table 1 imposes an extraneous ratio condition and reversed $\mathcal{R}$ bounds.
  - **SEC**: true condition is $0 \le f_1 - f_3 - \theta \wedge 0 \le f_1 - f_3 - \theta + 2\theta\varphi - \varphi\mathcal{R}$ (`subsec53_sec_iff`); Table 1 includes the opposite sign on $4\theta\varphi$ and an inaccurate $\mathcal{R}$ upper bound.
  - On genuine $P(GR_4)$ GRW spacetimes ($f_1 - f_3 - \theta = 0$, $\mathcal{R} = 4\theta$, $\kappa, f', \varphi > 0$), `subsec53_grw_epochs_ec` proves exact equivalences: NEC always holds, TEC/WEC/DEC hold iff $\theta \ge 0$, and SEC holds iff $\theta \le 0$.
- **Lean verification**: `subsec53_{nec,tec,wec,dec,sec}_iff`, `subsec53_grw_epochs_ec`, `table1_refutation_false_negative`, `table1_refutation_false_positive` in [`PerfectFluidAndFOfR.lean`](Papers/arxiv_2406_16113/PerfectFluidAndFOfR.lean), and explicit false-negative/false-positive parameter tuples `table1_{nec,tec,wec,dec,sec}_counterexamples` in [`Witnesses.lean`](Papers/arxiv_2406_16113/Witnesses.lean).

## Source & Attribution

- **Title**: *Pseudo generalized Ricci-recurrent spacetimes with certain applications to modified gravity*
- **Author(s)**: Uday Chand De, Krishnendu De
- **Copyright**: Copyright © 2024 Uday Chand De, Krishnendu De (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.16113 (`arXiv:2406.16113v1`); DOI: https://doi.org/10.1016/j.cjph.2024.05.025; Chinese Journal of Physics (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes `arXiv:2406.16113v1` (the sole and latest arXiv version matching `arxiv_metadata.json`) in Lean 4 (`v4.36.0`) inside `namespace Papers.arxiv_2406_16113`.

All declarations and proofs compile with zero `sorry`s strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external megatheorems. All geometric structures are stated on canonical pseudo-Riemannian, Lorentzian, and generalized Robertson–Walker (`grwWarpedMetric`) manifold carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

### Scope & Modeling Notes

- **GRW characterization (Theorem A, lines 247–255)**: The source cites Mantica–Molinari (2017) for the characterization of 4D GRW spacetimes by equations (4.1)–(4.2) (`IsGRWTorseFormingData`). Every theorem in Sections 3 and 5 builds directly on equations (4.1)–(4.2). We formalize `IsGRWTorseFormingData` and prove in `grwWarpedMetric_isGRWTorseFormingData` that every 4D warped-product GRW spacetime `U ×_f F` with `f', f'' ≠ 0` satisfies `IsGRWTorseFormingData`; the local warped-product reconstruction converse of the cited literature theorem is outside the paper's proof chain and is not formalized separately.
- **Section 5.1 numerical surface plots (Figures 1–5, lines 718–747)**: Figures 1–5 display 3D plots of equations (5.11)–(5.12) over `(θ, \mathcal{R}) ∈ [1, 3]^2` with unspecified `(μ, \mathcal{R}_c, f_1)`. The formalization proves the exact analytic derivatives (`tanhGravityModel`, `deriv_tanhGravityModel`, `deriv_deriv_tanhGravityModel`, `deriv_deriv_deriv_tanhGravityModel`), derivative positivity regimes (`deriv_tanhGravityModel_pos`, `deriv_deriv_tanhGravityModel_pos`), exact connected equations (`tanhGravityModel_true_eqs`), and counterexamples to equations (5.11)–(5.12) (`tanhGravityModel_paper_eqs_5_11_5_12_discrepancy`, `tanhGravityModel_paper_eqs_5_11_5_12_refutation`); rendered plots are not represented in Lean (visually, Figure 3 also takes negative values near `θ = 1, \mathcal{R} ∈ [2, 3]` despite the prose text).
- **Joint non-vacuity**: All standing hypotheses (4D Lorentzian signature, `IsPseudoGenRicciRecurrent`, `IsGRWTorseFormingData`, Einstein field equations, `IsDarkEnergyEpoch`, and `SatisfiesFOfRGravity`) are jointly realized by the 4-dimensional de Sitter GRW spacetime `ℝ ×_{e^t} ℝ³` (`deSitter_joint_witness`).
- **Source discrepancies & repairs**: Several compiled calculations and statements in `arXiv:2406.16113v1` (Section 2 example, eqs. (4.22)–(4.28), Corollary 1 items (2)–(3), Theorem 6 / eqs. (10z)–(19z), Corollary 2 eq. (21z), Remark 1 item 3, eqs. (5.11)–(5.12), Theorem 7 eq. (d7), and Table 1) exhibit mathematical discrepancies documented with verified Lean counterexamples and amended theorems in [Formalization Notes](#formalization-notes).

## Module Structure

- [`Papers/arxiv-2406.16113.lean`](Papers/arxiv_2406_16113/): Public umbrella re-exporting all submodules below.
- [`Papers/arxiv-2406.16113/Defs.lean`](Papers/arxiv_2406_16113/Defs.lean): Covariant 1-form, Hessian (`covHessian`), and d'Alembertian (`dAlembertian`) calculus; `IsPseudoGenRicciRecurrent`, `IsGRWTorseFormingData`, perfect-fluid and Einstein field equations; Mantica–Molinari compatibility equivalence (`isRiemannCompatible_iff_isWeylCompatible_and_ricciCompat`); kinematic tensors (`accelVec`, `vorticityForm`, `shearForm`, `IsStaticSpacetime`); `f(\mathcal{R})` operators (`SatisfiesFOfRGravity`), energy conditions (`SatisfiesNEC`, `SatisfiesTEC`, `SatisfiesSEC`, `SatisfiesDEC`, `SatisfiesWEC`), and `tanhGravityModel`.
- [`Papers/arxiv-2406.16113/GRWSpacetime.lean`](Papers/arxiv_2406_16113/GRWSpacetime.lean): Section 3 identities (4.3)–(4.10), collapse to `Ric = θ g` and dark energy, Theorems 1–4, Corollary 1, eqs. (4.21)–(4.28) corrections and refutations, and warped-product bridge `grwWarpedMetric_isGRWTorseFormingData`.
- [`Papers/arxiv-2406.16113/PerfectFluidAndFOfR.lean`](Papers/arxiv_2406_16113/PerfectFluidAndFOfR.lean): Section 4 Theorem 5 classification (`pgr4_pfs_classification`); Section 5 `f(\mathcal{R})` trace/effective equations, GRW identities, impossibility (`thm6_parallel_v_impossible`) and amended Theorem 6 (`thm6_repaired_constant_R`), Discussion proposition (`pgr4_grw_fOfR_isPerfectFluidEMT`), amended Corollary 2, Remark 1, Subsection 5.1 `tanh` equations, Theorem 7 (`thm7_p_eq`, `thm7_sigma_eq_repaired`), Subsection 5.3 effective equations, and Table 1 equivalences and refutations.
- [`Papers/arxiv-2406.16113/Witnesses.lean`](Papers/arxiv_2406_16113/Witnesses.lean): 4D de Sitter GRW joint witness (`deSitter_joint_witness`), Section 2 metric degeneracy/asymmetry/recurrence counterexamples (`sec2_not_isPseudoGenRicciRecurrent`), and Section 5 numerical counterexamples.

## Source-to-Lean Correspondence

| Compiled Source Item | Lean Declaration(s) | Status |
|:--- |:--- |:--- |
| Sec. 1, eqs. (1.1)–(1.4) | `IsPerfectFluidRicci`, `IsPerfectFluidSpacetime`, `perfectFluidEMT`, `SatisfiesEinsteinFieldEqs`, `perfectFluid_efe_iff` | Faithful |
| Sec. 1, eqs. (1.7)–(1.8) | `IsPseudoGenRicciRecurrent` | Faithful |
| Sec. 1, eq. (1.9) | `grw_pgr4_mvfderiv_scalarCurvature` | Faithful |
| Sec. 1, Tsujikawa model | `tanhGravityModel`, `deriv_tanhGravityModel_pos`, `deriv_deriv_tanhGravityModel_pos` | Faithful |
| Sec. 2, eqs. (2.1)–(2.14) | `sec2Metric_isLorentzianMetric`, `sec2BilinCLM_degenerate_*`, `sec2DMatrix_not_isSymm`, `sec2_derivRicci_*`, `sec2_not_isPseudoGenRicciRecurrent`, `deSitter_joint_witness` | Repaired (see `## Formalization Notes`) |
| Sec. 3, Thm A / eqs. (4.1)–(4.2) | `IsGRWTorseFormingData`, `grwWarpedMetric_isGRWTorseFormingData` | Faithful (direct characterization) |
| Sec. 3, eqs. (4.3)–(4.10) | `pgr4_grw_covDerivRicci_*`, `pgr4_grw_phi_mul_ricci`, `pgr4_grw_dtheta_wedge_u`, `pgr4_grw_mvfderiv_theta`, `pgr4_grw_ricci_eq`, `pgr4_grw_f1_sub_f3_sub_theta_eq_zero`, `pgr4_grw_isRicciProportional` | Faithful |
| Sec. 3, Theorem 1 | `pgr4_grw_isPerfectFluidSpacetime` | Faithful |
| Sec. 3, eqs. (4.11)–(4.13) & Cor. 1 | `pgr4_grw_efe_equations`, `pgr4_grw_cor1`, `pgr4_grw_cor1_vacuity`, `pgr4_grw_isDarkEnergyEpoch` | Faithful (vacuity noted) |
| Sec. 3, Def. 1 & eq. (4.14) | `IsRiemannCompatible`, `IsWeylCompatible`, `SatisfiesRicciCompatibility`, `isRiemannCompatible_iff_isWeylCompatible_and_ricciCompat` | Faithful |
| Sec. 3, Theorem 2 | `pgr4_grw_every_vector_isRiemannCompatible`, `pgr4_grw_every_vectorField_isRiemannCompatible` | Faithful |
| Sec. 3, eqs. (4.18)–(4.28) & Thm 3 | `pgr4_grw_riemann_u_y_z_u`, `pgr4_grw_mvfderiv_phi_add_sq`, `pgr4_grw_eq426_428_refutation`, `pgr4_grw_electricWeylPart_eq_zero` | Thm 3 faithful; intermediate eqs. repaired |
| Sec. 3, Theorem 4 | `pgr4_grw_indefiniteWeylTensor_ortho_eq_zero`, `pgr4_grw_indefiniteWeylTensor_eq_zero` | Faithful |
| Sec. 4, eqs. (5.1)–(5.10), (c5) & Thm 5 | `pgr4_pfs_*`, `pgr4_pfs_beta_zero_darkEnergy`, `pgr4_pfs_beta_ne_zero_static`, `pgr4_pfs_classification` | Faithful |
| Sec. 5, eqs. (36)–(41) | `SatisfiesFOfRGravity`, `fOfRCurvatureEMT`, `fOfREffectiveEMT`, `fOfR_trace_eq`, `fOfR_einstein_effective` | Faithful |
| Sec. 5, eqs. (ee5), (eee5), (1z)–(9z) | `grw_pgr4_beta_eq`, `grw_pgr4_ricci_scalar_eq`, `grw_pgr4_*_z`, `grw_pgr4_four_mul_theta_eq_scalarCurvature`, `grw_pgr4_theta_const`, `grw_pgr4_v_eq` | Faithful |
| Sec. 5, eqs. (10z)–(19z) & Thm 6 | `thm6_parallel_v_impossible`, `grw_pgr4_hessian_R_of_v_eq_and_parallel`, `eq10z_discrepancy_iff`, `eq13z_trace_true`, `eq14z_refutation`, `fOfR_const_perfectFluid_true_coeffs`, `thm6_repaired_constant_R` | Repaired (see `## Formalization Notes`) |
| Sec. 5, Corollary 2 & eqs. (20z)–(21z) | `cor2_true_formulas`, `cor2_eq21z_refutation`, `eq_21z_refutation` | Repaired (see `## Formalization Notes`) |
| Sec. 5, Remark 1 & eq. (22z) | `remark1_epochs_and_refutation`, `remark1_radiation_era_refutation`, `remark1_radiation_era_counterexample` | Repaired (see `## Formalization Notes`) |
| Subsec. 5.1, eqs. (5.11)–(5.12) | `tanhGravityModel_true_eqs`, `tanhGravityModel_paper_eqs_5_11_5_12_discrepancy`, `tanhGravityModel_paper_eqs_5_11_5_12_refutation` | Repaired (see `## Formalization Notes`) |
| Subsec. 5.2, Theorem 7 & eqs. (d2)–(d7) | `fOfR_const_reduced_eq`, `fOfR_const_ricci_eq`, `fOfR_const_sum_and_p_rel`, `thm7_p_eq`, `thm7_sigma_eq_repaired`, `eq_d7_refutation`, `eq_d7_counterexample` | Repaired (see `## Formalization Notes`) |
| Subsec. 5.3, Table 1 & eqs. (d8)–(d12) | `effectivePressure`, `effectiveEnergyDensity`, `fOfREffectiveEMT_const_eq`, `subsec53_pEff_eq`, `subsec53_sigmaEff_eq`, `subsec53_*_iff`, `subsec53_grw_epochs_ec`, `table1_refutation_*`, `table1_*_counterexamples` | Repaired (see `## Formalization Notes`) |
| Sec. 6, Discussion proposition | `pgr4_grw_fOfR_isPerfectFluidEMT` | Faithful |
