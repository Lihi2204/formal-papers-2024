# A Fast Cosine Transformation Accelerated Method for Predicting Effective Thermal Conductivity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, discretization, preconditioned iterative
solver theory, fast cosine/Fourier transform identities, condition-number bounds, and analytical
homogenization benchmarks of `arXiv:2404.02433` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero external megatheorem axioms and zero open-conjecture
hypotheses.

## Formalization Notes

Formalization notes documenting minor typographical and quantifier discrepancies in the compiled
TeX source `main-text.tex` (`arXiv:2404.02433v1`, compiled with
`\setreviewsoff` from `latex-commands.tex`), together with the corresponding Lean 4 declarations
and counterexamples under standard Lean axioms.

### 1. Outward Darcy Flux Sign in Eq. (2) (`main-text.tex:118`)

- **Source text (`arXiv:2404.02433v1`, `main-text.tex:118`)**:
  $$\kappa^z_{\mathrm{eff}} := \frac{L^z \int_{\Gamma_{\mathrm{out}}} \bm{n}\cdot \mathbb{K}\nabla p \,\mathrm{d}A}{L^x L^y (p_{\mathrm{in}} - p_{\mathrm{out}})}.$$
- **Note**: When rewriting the governing PDE Eq. (1) (`main-text.tex:100–102`) as
  the mixed system Eq. (3) (`main-text.tex:182–190`), the heat flux is defined
  with a minus sign, $\bm{v} = -\mathbb{K}\nabla p$ (`main-text.tex:182`), and the discrete
  effective conductivity formula Eq. (6) (`main-text.tex:209–211`) sums
  the outward flux $\bm{v}_h \cdot \bm{n}$ across $\Gamma_{\mathrm{out}}$, recovering
  $+\kappa^z > 0$ when $p_{\mathrm{in}} > p_{\mathrm{out}}$. Omitting the minus sign before
  $\mathbb{K}\nabla p$ in Eq. (2) negates the conductivity on a homogeneous
  medium.
- **Lean formalization & counterexample**:
  `Papers.arxiv_2404_02433.homogeneousAffinePressure_effectiveConductivity` in
  `Papers/arxiv_2404_02433/Discretization.lean` proves that the outward-flux integral recovers
  $\kappa^z$, while `Papers.arxiv_2404_02433.homogeneousAffinePressure_unnegated_effectiveConductivity`
  proves that evaluating the unnegated integral on any positive homogeneous RVE with
  $p_{\mathrm{in}} \neq p_{\mathrm{out}}$ yields $-\kappa^z < 0$.

### 2. Diagonal vs. Off-Diagonal Quantification in Lemma 3.1 (`main-text.tex:406–412`)

- **Source text (`arXiv:2404.02433v1`, `main-text.tex:406–412`)**:
  Lemma 3.1 states that if constants $0 < \Lambda' \le \Lambda''$ satisfy
  $\Lambda' a_{\mathrm{ref}}(z_h, q_h) \le a(z_h, q_h) \le \Lambda'' a_{\mathrm{ref}}(z_h, q_h)$
  for all $z_h$ and $q_h \in W_h$, then $\mathrm{cond}(\mathtt{A}_{\mathrm{ref}}^{-1}\mathtt{A}) \le
  \Lambda'' / \Lambda'$.
- **Note**: As an implication, the literal two-argument statement holds, because its hypothesis
  specializes at $q_h = z_h$ to the diagonal quadratic-form bounds used in Rayleigh-quotient
  estimates. However, on any spatially heterogeneous medium, there exist off-diagonal pairs
  $(z_h, q_h) \in W_h \times W_h$ with $a_{\mathrm{ref}}(z_h, q_h) = 0$ and $a(z_h, q_h) \neq 0$,
  so no positive constants $\Lambda' \le \Lambda''$ can satisfy the two-argument hypothesis; the
  paper's subsequent ratio bounds (`main-text.tex:416–418`) establish the diagonal quadratic-form
  inequality $q_h = z_h$.
- **Lean formalization & counterexample**:
  `Papers.arxiv_2404_02433.lem_cond_quad` in `Papers/arxiv_2404_02433/Preconditioner.lean` proves
  the condition-number bound from diagonal quadratic bounds $q_h = z_h$ (with literal two-argument
  corollary `Papers.arxiv_2404_02433.lem_cond_bilin`), and
  `Papers.arxiv_2404_02433.counterexample_lem_cond_off_diagonal_vacuous` in
  `Papers/arxiv_2404_02433/Counterexamples.lean` proves that on a positive heterogeneous
  $2 \times 2 \times 2$ grid (`κx ∈ {1, 4}`), no $0 < \Lambda' \le \Lambda''$ satisfy the
  two-argument inequality for any positive homogeneous reference medium.

### 3. Outlet Denominator in $\Lambda'$ and $\Lambda''$ (`main-text.tex:416–417`)

- **Source text (`arXiv:2404.02433v1`, `main-text.tex:416–417`)**:
  The fifth entry in the $\min$/$\max$ definitions of $\Lambda'$ and $\Lambda''$ is printed as
  $\kappa^{\mathrm{out}}_{\min} / \kappa^{\mathrm{in}}_{\mathrm{ref}}$ and
  $\kappa^{\mathrm{out}}_{\max} / \kappa^{\mathrm{in}}_{\mathrm{ref}}$.
- **Note**: The fifth bilinear term $a^{\mathrm{out}}_{\mathrm{ref}}$ in Eq. (9) (`main-text.tex:377`) carries
  coefficient $\kappa^{\mathrm{out}}_{\mathrm{ref}}$, matching the linear program
  Eq. (11) (`main-text.tex:430–438`, specifically lines 434 and 436, which
  use $c^{\mathrm{out}} + \lambda' \le \log \kappa^{\mathrm{out}}_{\min}$ and
  $c^{\mathrm{out}} + \lambda'' \ge \log \kappa^{\mathrm{out}}_{\max}$) and
  Eq. (12) (`main-text.tex:440–442`, where
  $\kappa^{\mathrm{out}}_{\mathrm{ref}} = \exp c^{\mathrm{out}}_*$). Dividing the outlet extrema by
  $\kappa^{\mathrm{in}}_{\mathrm{ref}}$ fails when $\kappa^{\mathrm{in}}_{\mathrm{ref}} \neq
  \kappa^{\mathrm{out}}_{\mathrm{ref}}$.
- **Lean formalization & counterexample**:
  `Papers.arxiv_2404_02433.lambdaLower` and `Papers.arxiv_2404_02433.lambdaUpper` in
  `Papers/arxiv_2404_02433/Preconditioner.lean` divide the fifth entry by `ref.κOut`, and
  `Papers.arxiv_2404_02433.counterexample_literal_lambda_fifth_term_inlet` in
  `Papers/arxiv_2404_02433/Counterexamples.lean` exhibits positive $2 \times 2 \times 2$
  conductivities and a positive reference medium (`ref.κIn = 1`, `ref.κOut = 1/10`) violating both
  the quadratic upper bound and the condition-number bound under the printed fifth denominator.

### 4. Summation Upper Limit in Definition 3.2 (`main-text.tex:463, 467`)

- **Source text (`arXiv:2404.02433v1`, `main-text.tex:463, 467`)**:
  For $u \in \mathbb{R}^N$, the forward and backward 1D DCT formulas in Definition 3.2 — Eq. (13)
  and Eq. (14) — print the upper summation limits as $\sum_{i=0}^{N}$ and $\sum_{i'=0}^{N}$.
- **Note**: Indexing an $N$-component vector from $0$ runs through $N - 1$ (as written in the 2D
  transform formulas on `main-text.tex:488–490`). Including an extra $N$-th term breaks DCT
  inversion.
- **Lean formalization & counterexample**:
  `Papers.arxiv_2404_02433.forwardDCT1D` and `Papers.arxiv_2404_02433.backwardDCT1D` in
  `Papers/arxiv_2404_02433/CosineSolver.lean` sum over `Fin N` (`0` through `N - 1`), and
  `Papers.arxiv_2404_02433.counterexample_literal_dct1d_upper_limit_N` in
  `Papers/arxiv_2404_02433/Counterexamples.lean` verifies at $N = 2$ on the constant vector
  $u \equiv 1$ that summing `0..N` yields $2 \neq 1$ at index $1$ and fails inversion.

### 5. Spectral Summand in 2D Backward DFT and Input Vector in `iFCT-Pre` (`main-text.tex:594, 632–633`)

- **Source text (`arXiv:2404.02433v1`, `main-text.tex:594, 632–633`)**:
  Line 594 writes $w_{i,j} = \frac{1}{N^x N^y} \sum_{i'=0}^{N^x-1}\sum_{j'=0}^{N^y-1} \hat{w}_{i,j}
  \exp(\dots)$ with unprimed $\hat{w}_{i,j}$, and lines 632–633 write
  $\hat{w}_{0,j'} = \exp(\mathrm{i}\pi j'/(2N^y))(\hat{v}_{0,j'} - \mathrm{i}\hat{w}_{0, N^y-j'})$
  and $\hat{w}_{i',0} = \exp(\mathrm{i}\pi i'/(2N^x))(\hat{v}_{i',0} - \mathrm{i}\hat{w}_{N^x-i',0})$
  with $\hat{w}$ on the right-hand side.
- **Note**: In the backward 2D DFT (`main-text.tex:594`), the summand is $\hat{w}_{i',j'}$. In
  Makhoul's `iFCT-Pre` preprocessing map (`main-text.tex:632–633`, matching the interior branch on
  line 630), the axis-boundary terms combine the real input cosine coefficients
  $-\mathrm{i}\hat{v}_{0, N^y - j'}$ and $-\mathrm{i}\hat{v}_{N^x - i', 0}$.
- **Lean formalization & counterexample**:
  `Papers.arxiv_2404_02433.backwardDFT2D` and `Papers.arxiv_2404_02433.iFctPre2D` in
  `Papers/arxiv_2404_02433/FastCosine.lean` use `wHat i' j'` and `vHat`, proving exact equivalence
  `iFct2D_eq_backwardDCT2D` and zero imaginary part `im_backwardDFT2D_iFctPre2D_eq_zero`. In
  `Papers/arxiv_2404_02433/Counterexamples.lean`,
  `Papers.arxiv_2404_02433.counterexample_idft_unprimed_index` shows the unprimed summand
  annihilates mode $(1, 0)$ on $2 \times 2$, and
  `Papers.arxiv_2404_02433.counterexample_ifct_pre_self_referential_rhs` shows on $2 \times 2$
  that solving all four printed `iFCT-Pre` equations (`main-text.tex:630–634`) yields a complex
  `backwardDFT2D` output with nonzero imaginary part that does not recover `backwardDCT2D`.

### 6. Internal-Face Non-Emptiness in Eqs. (10)–(12) (`main-text.tex:416–442`)

- **Source text (`arXiv:2404.02433v1`, `main-text.tex:416–442`)**:
  Eqs. (10)–(12) define $\kappa^x_{\min}, \kappa^x_{\max}, \kappa^y_{\min}, \kappa^y_{\max},
  \kappa^z_{\min}, \kappa^z_{\max}$ as minima and maxima over internal faces in each coordinate
  direction and minimize $\lambda'' - \lambda'$ over the ten resulting logarithmic constraints.
- **Note**: Internal faces along each axis exist if and only if $N^x \ge 2$, $N^y \ge 2$, and
  $N^z \ge 2$. Accordingly, the extremal-conductivity and reference-parameter LP declarations in
  `Preconditioner.lean` explicitly assume `2 ≤ Nx`, `2 ≤ Ny`, `2 ≤ Nz` so all internal face sets
  are nonempty without totalization dummy values, whereas Lemma 3.1 (`lem_cond_quad`),
  Proposition 3.3 (`prop_cond`), the DCT/FCT solvers (`solveRefPreconditioner_spec`,
  `solveRefPreconditionerFCT_spec`), and `precondCondNumber_centerBallGrid_le_contrastRatio` hold
  for all positive grid dimensions `Nx, Ny, Nz ≥ 1`.

## Source & Attribution

- **Title**: *A fast cosine transformation accelerated method for predicting effective thermal conductivity*
- **Author(s)**: Changqing Ye, Shubin Fu, Eric T. Chung
- **Copyright**: Copyright © 2024 Changqing Ye, Shubin Fu, Eric T. Chung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.02433 (`arXiv:2404.02433v1`; revised `easyReview` TeX source compiled with `\setreviewsoff`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Summary

- **Axiomatic foundation**: Proved strictly under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with zero custom axioms or megatheorems.
- **Canonical shared carriers**: Stated on `Mathlib` and `PaperLib` carriers including
  `Matrix.PosDef`, `Matrix.PosSemidef`, `Matrix.IsSymm`, `Matrix.IsSymm.minEigenvalue`,
  `Matrix.IsSymm.maxEigenvalue`, `Matrix.PosDef.spectralCond`, `Matrix.l2CondNumber`,
  `Matrix.IsTridiagonal`, `Matrix.poissonTridiag`, `Matrix.discreteSineMode`,
  `Matrix.neumannLaplacian1D`, `Matrix.discreteCosineMode`, `Matrix.dctTwoMatrix`,
  `Matrix.dftMatrix`, `Matrix.cgIterate`, `Matrix.energyNorm`, `CFC.sqrt`,
  `NumericalAnalysis.DiscontinuousGalerkin.harmonicMean`, and
  `LinearProgramming.IsIneqPrimalOptimal`.
- **Empirical exclusions**: Hardware wall-clock timing tables, GPU memory measurements, and
  single- vs. double-precision floating-point experiments in Section 4 are empirical benchmarks;
  all analytical coefficient models, manufactured PDE solutions, contrast-ratio bounds, and LP vs.
  unit-reference anisotropy comparisons from Section 4 are formalized in `Benchmarks.lean`.
- **Statement notes**: Five minor notation/quantifier discrepancies in the compiled manuscript
  (plus the explicit `2 ≤ Nx, Ny, Nz` non-emptiness guard for internal-face extrema in Eqs.
  (10)–(12)) are documented in `## Formalization Notes` and `Counterexamples.lean`.

## Module Overview (`namespace Papers.arxiv_2404_02433`)

| Module | Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2404_02433/Defs.lean` | Structured 3D grid, harmonic face conductivities, TPFA & reference bilinear forms and SPD matrices | `GridIndex`, `scaledConductivity`, `harmonicFaceX/Y/Z`, `tpfaBilinear`, `tpfaMatrix`, `posDef_tpfaMatrix`, `tpfaRhs`, `discreteEffectiveConductivityZ`, `HomogeneousReference`, `refBilinear`, `refMatrix`, `posDef_refMatrix` |
| `Papers/arxiv_2404_02433/Discretization.lean` | Section 2.1 continuous RVE flux conservation & affine benchmark; Section 2.2 `RT₀` trapezoidal quadrature & TPFA reduction | `continuous_boundary_flux_conservation`, `mixed_variational_integration_by_parts`, `homogeneousAffinePressure_effectiveConductivity`, `ActiveFace`, `trapezoidal_quadrature_rt0_x`, `trapezoidal_variational_iff_reconstructedFaceFlux`, `forall_sum_reconstructedFaceFlux_eq_zero_iff_tpfaMatrix_mulVec`, `sum_outletFaceFlux_eq_sum_inletFaceFlux`, `discreteEffectiveConductivityZ_homogeneousCellPressure` |
| `Papers/arxiv_2404_02433/Preconditioner.lean` | Section 3.1 SPD similarity, Lemma 3.1, PCG Algorithm 1 & Chebyshev rate, LP reference parameter selection | `precondCondNumber`, `symmPrecondMatrix`, `spectralCond_eq_l2CondNumber`, `lem_cond_quad`, `lem_cond_bilin`, `PCGState`, `pcgStep`, `pcgIterate`, `pcgStep_iterate_p_eq_pcgIterate`, `energyNorm_pcgIterate_sub_le`, `energyNorm_pcgStep_iterate_sub_le`, `IsRefLPOptimal`, `isRefLPOptimal_lpFromPositiveRef_iff`, `maxRatio_le_lambdaUpper_div_lambdaLower`, `precondCondNumber_refOfLP_le_maxRatio`, `optimalRefLP`, `optimalReference`, `precondCondNumber_optimalReference_le_maxRatio`, `isIneqPrimalOptimal_optimalRefLP` |
| `Papers/arxiv_2404_02433/CosineSolver.lean` | Section 3.2 1D/2D DCT-2, Neumann Laplacian diagonalization, tridiagonal fibers `T_{i',j'}`, Algorithm 3 solver | `forwardDCT1D`, `backwardDCT1D`, `dct1DEquiv`, `forwardDCT2DSlices`, `backwardDCT2DSlices`, `refTridiagFiber`, `isTridiagonal_refTridiagFiber`, `posDef_refTridiagFiber`, `orthoDCT2DEquiv`, `refBilinear_eq_sum_orthoDCT2DEquiv`, `solveRefPreconditioner_spec` |
| `Papers/arxiv_2404_02433/ConditionBounds.lean` | Section 3.2 Proposition 3.3 two-sided `(Nz)²` condition-number bounds | `spectralCond_mem_Icc_of_quadratic_sandwich`, `maxEigenvalue_refMatrix_unitReference_mem_Icc`, `minEigenvalue_refMatrix_unitReference_eq`, `minEigenvalue_refMatrix_unitReference_mem_Icc`, `condLowerConst`, `condUpperConst`, `prop_cond_explicit`, `prop_cond_l2CondNumber`, `prop_cond_precondCondNumber_one`, `prop_cond` |
| `Papers/arxiv_2404_02433/FastCosine.lean` | Section 3.3 Makhoul 2D `FCT` & `iFCT` via 2D DFT, Hermitian conjugate symmetry, FCT solver | `forwardDFT2D`, `backwardDFT2D`, `fctPrePerm1D`, `fctPre2D`, `fctPost2D`, `fct2D_eq_forwardDCT2D`, `iFctPre2D`, `im_backwardDFT2D_iFctPre2D_eq_zero`, `iFct2D_eq_backwardDCT2D`, `fct_wHat_conjSymm`, `iFctPre2D_conjSymm`, `solveRefPreconditionerFCT_spec` |
| `Papers/arxiv_2404_02433/Benchmarks.lean` | Section 4 smooth, center-ball, and anisotropic channel RVEs; joint non-vacuity witness | `neg_divergence_smoothFlux_eq_source`, `contrastRatio`, `precondCondNumber_centerBallGrid_le_contrastRatio`, `channelGrid8_extremal_conductivities`, `anisotropic_channel_opt_lt_one_bound`, `exists_anisotropic_strict_precondCondNumber_lt`, `joint_heterogeneous_rve_witness` |
| `Papers/arxiv_2404_02433/Counterexamples.lean` | Compiling counterexamples for `## Formalization Notes` | `counterexample_lem_cond_off_diagonal_vacuous`, `counterexample_literal_lambda_fifth_term_inlet`, `counterexample_literal_dct1d_upper_limit_N`, `counterexample_idft_unprimed_index`, `counterexample_ifct_pre_self_referential_rhs` |
