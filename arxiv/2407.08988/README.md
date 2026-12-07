# FEM on Nonuniform Meshes for Nonlocal Laplacian: Semi-analytic Implementation in One Dimension (`arXiv:2407.08988v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, semi-analytic stiffness matrix representations,
asymptotic horizon limits, mesh conditioning analysis, and discrete finite element schemes in
`arXiv:2407.08988v1`.

## Formalization Notes

The notes below record seven statement discrepancies, omitted normalization factors, scaling
conventions, and domain-collar conventions encountered while formalizing the compiled LaTeX source
`arxiv-version-CSW2024.tex` of:

- Hongbin Chen, Changtao Sheng, and Li-Lian Wang, *"FEM on nonuniform meshes for nonlocal
  Laplacian: Semi-analytic Implementation in One Dimension"*, `arXiv:2407.08988v1` (2024).

Each note cites the exact compiled location in `arXiv:2407.08988v1`, states a concrete mathematical
counterexample proved on canonical carriers in [`Errata.lean`](Papers/arxiv_2407_08988/Errata.lean) under the paper's
standing assumptions, and summarizes the amended statement proved in the formalization.

---

### 1. Outer Integration Domain in Eqs. (2.3)–(2.4) vs Eq. (2.10) (Theorem 2.1)

- **Compiled location**: Section 2, Eqs. (2.3)–(2.4) vs proof of Theorem 2.1, Eq. (2.10).
- **Observation**: Eq. (2.4) defines the stiffness matrix entries by integrating
  `x` over `\Omega = (a, b)`:
  `(S_\delta^\Omega)_{jk} = (1 / 2) \int_\Omega \int_{-\delta}^\delta (\phi_j(x + s) - \phi_j(x)) (\phi_k(x + s) - \phi_k(x)) \rho_\delta(|s|) \, ds \, dx`.
  In the proof of Theorem 2.1 (Eq. (2.10)), the outer integral is extended from
  `\Omega` to `\mathbb{R}` before applying Parseval's identity. Although `\phi_j(x) = 0` for
  `x \notin (a, b)`, the shifted hat function `\phi_j(x + s)` can be nonzero when
  `x \in (a - \delta, a] \cup [b, b + \delta)` and `x + s \in (a, b)` whenever `\delta` exceeds the
  distance from `\mathrm{supp}(\phi_j)` to `\partial\Omega` (in particular, at the boundary-adjacent
  interior nodes `j = 1` and `j = N` for every `\delta > 0`). Note that the standard symmetric
  nonlocal Dirichlet energy over `\Omega \cup \Omega_\delta` integrates over `\mathbb{R}` (up to
  the negligible interaction outside `\Omega \cup \Omega_\delta`), which agrees with Eq. (2.10)
  rather than Eq. (2.4).
- **Counterexample and formalization**: `nonlocalStiffnessΩ_ne_nonlocalStiffnessℝ_witness` evaluates both
  bilinear forms on the uniform two-element partition `y = (0, 1/2, 1)` of `(0, 1)` (`N = 1`) with
  `\delta = 1 / 2` and `\rho_\delta = smallHorizonFracKernel (1 / 2) 1`, proving
  `(S_\delta^\Omega)_{0,0} = 8 / 3 \neq 3 = (S_\delta^\mathbb{R})_{0,0}` while
  `S_\delta^\mathbb{R}` coincides identically with the Fourier stiffness formula
  `fourierStiffnessMatrix` (`nonlocalStiffnessℝ_eq_fourierStiffnessMatrix`). Both
  `nonlocalStiffnessΩ` and `nonlocalStiffnessℝ` are retained and analyzed explicitly.

---

### 2. Prefactor Singularity at `\alpha = 1` in Theorem 2.2 (Eq. (2.21))

- **Compiled location**: Section 2.1, Theorem 2.2, Eq. (2.21).
- **Observation**: Theorem 2.2 states for all `\alpha \in (0, 2)` that as `\delta \to \infty` with
  the truncated fractional kernel Eq. (2.19), the limiting entries `(S_\infty)_{jk}` equal
  `\widehat{C}_\alpha c_j (D_j^k)^{3 - \alpha} c_k^\top` for `\alpha \neq 1` and
  `\widehat{C}_\alpha c_j (D_j^k)^2 \ln D_j^k c_k^\top` for `\alpha = 1`, where Eq. (2.21) defines a
  single prefactor `\widehat{C}_\alpha = 1 / (2 \Gamma(4 - \alpha) \cos(\alpha \pi / 2))`. Note
  that the Mellin cosine identity Eq. (2.22) and Fourier integral representation Eq. (2.23) hold for
  all `\alpha \in (0, 2)` including `\alpha = 1`; the removable singularity occurs in the spatial
  formula `\widehat{C}_\alpha` of Eq. (2.21). At `\alpha = 1 \in (0, 2)`, `\cos(\pi / 2) = 0`, so
  the printed denominator `2 \Gamma(4 - \alpha) \cos(\alpha \pi / 2) = -2 \pi (\alpha - 1) + O((\alpha - 1)^2)`
  vanishes and `\widehat{C}_\alpha` diverges as `\alpha \to 1`. Expanding
  `(D_j^k)^{3 - \alpha} = (D_j^k)^2 (1 + (1 - \alpha) \ln D_j^k + O((1 - \alpha)^2))` and using the
  quadratic moment cancellation `c_j (D_j^k)^2 c_k^\top = 0` (`sum_secondDiffStencil_mul_dist_sq_eq_zero`)
  cancels `1 - \alpha` against `-2 \pi (\alpha - 1)` as `\alpha \to 1`, yielding the finite
  prefactor `+1 / (2 \pi)` paired with `+(D_j^k)^2 \ln D_j^k`.
- **Counterexample and formalization**: `infFracCoeff_denom_zero_and_blowup_at_one` proves that
  `2 * Real.Gamma (4 - 1) * Real.cos (1 * Real.pi / 2) = 0` and
  `|(2 * Real.Gamma (4 - \alpha) * Real.cos (\alpha * Real.pi / 2))⁻¹| \to +\infty` as
  `\alpha \to 1` (`\alpha \neq 1`), while `infStiffnessMatrix_one_witness` proves on
  `y = (-1, 0, 1)` that `nonlocalStiffnessℝ \delta (truncFracKernel \delta 1) y` converges as
  `\delta \to +\infty` to `infStiffnessMatrix y 1` with `(S_\infty)_{0,0} = (4 \log 2) / \pi > 0`
  using `infFracCoeff 1 = 1 / (2 * \pi)` and `infFracKernelEntry 1 z = z^2 \log z`
  (`tendsto_nonlocalStiffnessℝ_truncFracKernel_atTop`).

---

### 3. Small-Horizon Expansion in Corollary 2.1 (Eqs. (2.24)–(2.26))

- **Compiled location**: Section 2.2, Eq. (2.24) and Corollary 2.1, Eq. (2.25), the unnumbered
  display equation for `I_{jk}(s)` in the proof of Corollary 2.1 (between Eq. (2.25) and Eq. (2.26)),
  and Eq. (2.26).
- **Observation**: Three related discrepancies occur in the small-horizon expansion:
  1. **Boundary-slope jump matrix `B`**: In the proof of Corollary 2.1 (Eq. (2.26)), the
     `N \times (N + 1)` element-incidence matrix `E` has `N` rows (interior nodes `1, \dots, N`) and
     `N + 1` columns (elements `1, \dots, N + 1`), whereas `S_0^2` sums only over interior nodes
     `1, \dots, N`. Consequently,
     `E E^\top = S_0^2 + h_1^{-2} e_1 e_1^\top + h_{N+1}^{-2} e_N e_N^\top = S_0^2 + B` rather than
     `S_0^2`, adding the positive boundary-jump correction `B` (`boundaryJumpCorrection y`) for
     `S_\delta^\mathbb{R}` and `2 B` for `S_\delta^\Omega`.
  2. **Omitted `1 / 12` factor in the proof of Corollary 2.1**: The unnumbered display equation for
     `I_{jk}(s)` in the proof of Corollary 2.1 expands Eq. (2.6) without carrying the overall factor
     `1 / 12` in `g(z; s) = -(1 / 12)(|z + s|^3 - 2 |z|^3 + |z - s|^3)` (and then re-introduces
     `1 / 12` implicitly when integrating to obtain `c_\alpha = (2 - \alpha) / (6 (3 - \alpha))` in
     Eq. (2.26)).
  3. **Last element step `h_{N+1}` in Eq. (2.24)**: Eq. (2.24) states the small-horizon condition as
     `0 < \delta \le h := \min_{1 \le j \le N} h_j`, omitting the final subinterval length
     `h_{N+1} = x_{N+1} - x_N` on which `\phi_N` is supported.
- **Counterexample and formalization**:
  - `smallHorizon_missing_boundaryJumpCorrection_uniformKnots` proves on the five-element uniform
    partition `FreeKnotSpline.uniformKnots 0 1 4` (`N = 4`, `\delta = 1 / 5 = h_{\min}`, `\alpha = 1`)
    that neither `S_\delta^\mathbb{R}` nor `S_\delta^\Omega` equals `S_0 - c_\alpha \delta S_0^2`,
    while `nonlocalStiffnessℝ_smallHorizonFracKernel` and `nonlocalStiffnessΩ_smallHorizonFracKernel`
    establish the exact identities `S_\delta^\mathbb{R} = S_0 - c_\alpha \delta (S_0^2 + B)` and
    `S_\delta^\Omega = S_0 - c_\alpha \delta (S_0^2 + 2 B)` whenever `0 < \delta \le meshMinStep y`
    (both still converging to `S_0` as `\delta \to 0^+`).
  - `nonuniformIEntry_missing_one_twelfth_witness` evaluates `I_{0,0}(1 / 2) = 3 / 8` on
    `y = (0, 1, 2)`, whereas the unscaled formula in the proof of Corollary 2.1 evaluates to
    `9 / 2 \neq 3 / 8` and agrees once multiplied by `1 / 12`
    (`nonuniformIEntry_fiveDiag_of_le_meshMinStep`).
  - `smallHorizon_last_meshStep_omitted_counterexample` shows on `y = (0, 2, 3)` (`h_1 = 2`,
    `h_2 = 1`) with `\delta = 3 / 2 \le h_1` that `\delta > h_{\min} = 1` and the cubic small-horizon
    identity strictly underestimates `(S_\delta^\mathbb{R})_{0,0}`.

---

### 4. Omitted `1 / 12` Factor in Remark 2.2 (Eqs. (2.30)–(2.32))

- **Compiled location**: Section 2.3, Remark 2.2, Eqs. (2.30), (2.31), and (2.32) (corresponding to
  `p = 0`, `p = 1`, and `p \ge 2`, respectively).
- **Observation**: Theorem 2.3 defines `\mathbb{I}_p(\tau)` in Eq. (2.29) with a leading factor
  `1 / 12`. In Remark 2.2 (Eqs. (2.30)–(2.32)), the expanded piecewise cubic polynomials omit this
  overall factor `1 / 12` across all branches (`p = 0` in Eq. (2.30), `p = 1` in Eq. (2.31), and
  `p \ge 2` in Eq. (2.32)).
- **Counterexample and formalization**: `uniformKernelI_missing_one_twelfth_witness` evaluates
  `uniformKernelI p (1 / 2)` for `p = 0, 1, 2` (`3 / 8`, `-1 / 6`, and `-1 / 48`), showing each
  differs by a factor of `12` from the unscaled polynomial in Eqs. (2.30)–(2.32), and
  `uniformKernelI_zero`, `uniformKernelI_one`, and `uniformKernelI_of_two_le` prove the exact
  piecewise formulas with the `1 / 12` prefactor restored (which also makes Remark 2.2 consistent
  with `uniformGenVec_smallHorizonFracKernel`).

---

### 5. Sign and Factor-of-`2` Convention Between Eq. (1.2) and Eq. (2.3) / Section 3.2 Example 3

- **Compiled location**: Section 1, Eq. (1.2); Section 2, Eq. (2.3); Section 3.2, Example 3 Case 1
  (local-limit ODE benchmark); and Section 3.3 (nonlocal Allen–Cahn equation vs semi-implicit
  scheme).
- **Observation**: Eq. (1.2) defines
  `\mathcal{L}_\delta u(x) = \frac{1}{2} \int_{-\delta}^\delta (u(x + s) - u(x)) \rho_\delta(|s|) \, ds`.
  For a kernel with unit second moment `\int_0^\delta s^2 \rho_\delta(s) \, ds = 1` (such as
  Eq. (2.24) or `\rho_\delta(s) = 3 / \delta^3`), Taylor expansion gives
  `\mathcal{L}_\delta u(x) = \frac{1}{2} u''(x) + O(\delta^2)`, and nonlocal integration by parts
  gives `\mathcal{A}_\delta(u, v) = (-2 \mathcal{L}_\delta u, v)` rather than
  `(\mathcal{L}_\delta u, v)`. Thus `\mathcal{A}_\delta(u_h, v_h) = (f, v_h)` with `f(x) = 2`
  discretizes `-2 \mathcal{L}_\delta u = 2` (whose `\delta \to 0` limit is `-u'' = 2` with exact
  solution `u(x) = 1 - x^2` in Section 3.2, Example 3 Case 1), whereas
  `\mathcal{L}_\delta(1 - x^2) = -1`. (Additionally, for `1 \le \alpha < 2` and `u'(x) \neq 0`,
  the unsymmetrized integrand `(u(x + s) - u(x)) \rho_\delta(|s|)` in Eq. (1.2) requires a
  principal-value or second-difference formulation `(u(x + s) + u(x - s) - 2 u(x))` to be Lebesgue
  integrable.)
- **Counterexample and formalization**: `nonlocalLaplacian_localLimitExactSol_neg_two_scaling` (`\alpha < 1`,
  `x \in (-1, 1)`), `nonlocalLaplacian_localLimitExactSol_zero_of_lt_two` (`\alpha < 2`, `x = 0`),
  and `nonlocalLaplacian_boxKernel_localLimitExactSol` prove `\mathcal{L}_\delta(1 - x^2) = -1 \neq 2`
  and `-2 \mathcal{L}_\delta(1 - x^2) = 2 = -(1 - x^2)''`, matching the proved Green identity
  `nonlocalBilinℝ_eq_neg_two_mul_integral_nonlocalLaplacian_mul`.

---

### 6. Suppressed Prefactor Constant in Section 3.1 Conditioning Bounds and Geometric Mesh Exponent `\alpha - 1`

- **Compiled location**: Section 3.1, the uniform-mesh and nonuniform-mesh condition-number
  estimates and the geometric-mesh asymptotic rate following the geometric mesh definition.
- **Observation**:
  1. Following standard numerical-analysis convention, the Section 3.1 conditioning estimates write
     `\mathrm{Cond}(S_\delta) \le \min\{\dots\}` while suppressing a mesh-independent positive
     constant `C > 0` (citing Zhou & Du 2010). Taken literally with `C = 1`, the nonlocal branch
     `N^\alpha \delta^{\alpha - 2}` can fall strictly below `1` for `\alpha < 2`, whereas every
     positive-definite stiffness matrix satisfies `1 \le \mathrm{Cond}(S_\delta)`.
  2. Substituting `h_{\max} / h_{\min} \sim q^{1 - N}` for the geometric mesh into the nonuniform
     conditioning estimate `(h_{\max} / h_{\min})^{\alpha - 1} N^\alpha \delta^{\alpha - 2}` gives
     a mesh-ratio factor `(q^{1 - N})^{\alpha - 1}` (`((1 / q)^{m - 2})^{\alpha - 1}`), whereas
     the text following the geometric mesh definition writes
     `\mathrm{Cond}(S_\delta) \sim q^{1 - N} N^\alpha`, omitting the exponent `\alpha - 1` whenever
     `\alpha \neq 2` (which changes the exponential growth rate as `N \to \infty`).
- **Counterexample and formalization**: `spectralCond_uniformKnots_unscaled_bound_counterexample` exhibits
  the non-degenerate `3 \times 3` interior stiffness matrix on the four-element uniform partition
  `FreeKnotSpline.uniformKnots 0 12 3` (`N = 3`, `n_{\mathrm{elem}} = 4`) with
  `0 < \delta = 5 \le (b - a) / 2 = 6` and `\alpha = 1`, proving `1 \le \mathrm{Cond}(S_\delta^\mathbb{R})`
  (`Matrix.PosDef.one_le_spectralCond`) while the unscaled `\min` evaluates to `3 / 5 < 1` (for
  `N = 3`) and `4 / 5 < 1` (for `n_{\mathrm{elem}} = 4`).
  `meshStepRatio_geometricMesh_missing_exponent_witness` proves on `geometricMesh 0 1 m (1 / 2)` at
  `\alpha = 1` that `(h_{\max} / h_{\min})^{\alpha - 1} = 1` for every `m \ge 2`, whereas the
  printed factor `(1 / 2)^{1 - m}` diverges to `+\infty` as `m \to \infty`, giving a counterexample to asymptotic
  equivalence `\sim`. `Conditioning.lean` formalizes the bound functions (`uniformCondBound`,
  `nonuniformCondBound`) and proves `nonuniformNonlocalBranch_geometricMesh_of_ge_half` with the
  `\alpha - 1` exponent intact.

---

### 7. Exterior Collar vs Full Closed Interval in Section 3.2, Example 4 (Nonlocal Helmholtz Problem)

- **Compiled location**: Section 3.2, Example 4 (nonlocal Helmholtz problem).
- **Observation**: On `\Omega = (-L, L)`, Example 4 writes the homogeneous constraint region as
  `\Omega_\delta = [-L - \delta, L + \delta]` instead of the exterior collar
  `[-L - \delta, -L] \cup [L, L + \delta]` used in Eq. (1.1) and the Section 3.3 nonlocal
  Allen–Cahn problem. Because `(-L, L) \subseteq [-L - \delta, L + \delta]`, setting `u = 0` on all
  of `[-L - \delta, L + \delta]` forces `u` and `\mathcal{L}_\delta u` to vanish identically on
  `(-L, L)`, which is incompatible with the inhomogeneous right-hand side `f(x) = k^2 \neq 0`.
- **Counterexample and formalization**: `helmholtz_full_interval_zero_inconsistent` proves that for any
  `L > 0`, `\delta \ge 0`, and `k \neq 0`, no function `u : \mathbb{R} \to \mathbb{R}` can satisfy
  both `\mathcal{L}_\delta u(x) - k^2 n(x) u(x) = k^2` on `(-L, L)` and `u = 0` on
  `[-L - \delta, L + \delta]`. `IsStrongNonlocalHelmholtzSol` in `VariationalSchemes.lean` (and
  `helmholtz_collar_zero_nontrivial_witness`) uses the exterior collar
  `nonlocalCollar (-L) L \delta = [-L - \delta, -L] \cup [L, L + \delta]`.

## Source & Attribution

- **Title**: *FEM on nonuniform meshes for nonlocal Laplacian: Semi-analytic Implementation in One Dimension*
- **Author(s)**: Hongbin Chen, Changtao Sheng, Li-Lian Wang
- **Copyright**: Copyright © 2024 Hongbin Chen, Changtao Sheng, Li-Lian Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.08988 (`arXiv:2407.08988v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2407_08988` and are proved under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external
megatheorems, and zero assumed open-conjecture hypotheses:

- **Section 1 & Section 2 (complete mathematical formalization)**: Nonlocal operator Eq. (1.2),
  homogeneous volume-constrained problems Eq. (1.1), fractional kernels Eqs. (2.19), (2.20), and
  (2.24), conforming piecewise-linear `P¹₀` finite element space Eqs. (2.1)–(2.2), bounded-domain
  and full-line variational bilinear forms and stiffness matrices (Eqs. (2.3), (2.4), and (2.10)),
  Theorem 2.1 (Eqs. (2.5)–(2.18)), Theorem 2.2 (Eqs. (2.21)–(2.23)), Corollary 2.1 and Remark 2.1
  (Eqs. (2.24)–(2.26)), and Theorem 2.3 and Remark 2.2 (Eqs. (2.27)–(2.32)).
- **Section 3 (analytical formulas, spectral bounds & discrete schemes)**:
  - **Section 3.1**: Exact step extrema and conditioning ratios `h_max / h_min` on uniform,
    boundary-graded, geometric, and Shishkin meshes; rigorous Rayleigh-quotient sandwich, positive
    definiteness, Fried-type spectral condition number bounds, and two-sided
    $\Theta(m^{-1}) = \Theta(h_{\max})$ smallest-eigenvalue bounds for the local limit matrix `S₀`;
    and the authors' numerically predicted nonlocal conditioning bound functions together with their
    uniform-mesh reduction, regime-crossover threshold, and evaluations/bounds on boundary-graded,
    geometric, and Shishkin meshes. (The paper states the nonuniform conditioning bound explicitly
    as an open numerical prediction rather than a proved theorem.)
  - **Sections 3.2 & 3.3**: Continuous problem formulations (steady nonlocal diffusion, nonlocal
    Helmholtz problem, and nonlocal Allen–Cahn equation), analytical benchmark solutions and kernels
    (Examples 1–4 and Allen–Cahn data), interior `P¹₀` mass matrix, nodal interpolation, Galerkin
    variational-to-matrix equivalences and unique solvability for steady and weighted
    reaction/Helmholtz systems, and variational equivalence, matrix positive-definiteness, and
    unique multi-step trajectory existence for the fully discrete semi-implicit nonlocal Allen–Cahn
    scheme. Empirical error-order plots and waveform figures in Section 3 are numerical
    illustrations outside theorem scope.
- **Statement discrepancies & repairs**: Seven statement discrepancies, omitted normalization
  constants (`1 / 12` in the proof of Corollary 2.1 and in Remark 2.2, Eqs. (2.30)–(2.32)),
  boundary-collar integral terms between Eq. (2.4) and Eq. (2.10) / Eq. (2.25), the `α = 1` pole in
  Eq. (2.21), the `-2` operator-to-bilinear-form scaling convention, and the collar domain in
  Section 3.2 Example 4 are documented in `## Formalization Notes` and accompanied by
  machine-checked counterexamples and sharp amended theorems in [`Errata.lean`](Papers/arxiv_2407_08988/Errata.lean).

## Module Architecture

| Module | Lines | Mathematical Contents |
|:--- | ---: |:--- |
| [`Meshes.lean`](Papers/arxiv_2407_08988/Meshes.lean) | 697 | `boundaryGradedMesh`, `midpointGradedMesh`, `geometricMesh`, `shishkinMesh`, strict interval subdivision proofs, endpoint/midpoint/symmetry properties, and uniform-mesh specialization at `γ = 1`. |
| [`MeshRatios.lean`](Papers/arxiv_2407_08988/MeshRatios.lean) | 616 | `meshStep`, `meshMaxStep`, `meshMinStep`, `meshStepRatio`, and exact step-ratio formulas and MVT bounds on uniform, boundary-graded, geometric, and Shishkin meshes. |
| [`Benchmarks.lean`](Papers/arxiv_2407_08988/Benchmarks.lean) | 385 | `ex1ExactSol`, `ex2ExactSol` (with derivative jump at `1 / 2`), `boxKernel` (unit second moment), `localLimitExactSol`, `fracPoissonExactSol`, `helmholtzPotSin`, `helmholtzPotPiecewise`, `allenCahnPotential`, `allenCahnReaction`, and `allenCahnInitData`. |
| [`NonlocalOperator.lean`](Papers/arxiv_2407_08988/NonlocalOperator.lean) | 1246 | `cutoffRadialKernel`, `fracKernelConst`, `fracKernel`, `truncFracKernel`, `smallHorizonFracKernel`, `nonlocalLaplacian` (bridged to `TauCeti.PDE.nonlocalOperator`), `nonlocalInteriorHat`, `nonlocalFESpace` (bridged to `FiniteElement.p1Submodule`), `nonlocalBilinΩ`, `nonlocalStiffnessΩ`, `nonlocalBilinℝ`, `nonlocalStiffnessℝ` (bridged to `TauCeti.PDE.nonlocalDirichletForm`), nonlocal Green identity, and `PosDef` of both stiffness matrices. |
| [`FourierStiffness.lean`](Papers/arxiv_2407_08988/FourierStiffness.lean) | 788 | `nodeDist`, `secondDiffStencil`, `cubicStencilKernel`, `nodeDistMatrix`, `nonuniformIEntry`, `fourierStiffnessMatrix`, hat-basis Fourier transform (`MeasureTheory.bochnerFourier`), improper cosine-polynomial integral via `Real.sineIntegral`, and `nonlocalStiffnessℝ_eq_fourierStiffnessMatrix` (Theorem 2.1). |
| [`UniformToeplitz.lean`](Papers/arxiv_2407_08988/UniformToeplitz.lean) | 648 | `uniformStep`, `toeplitzStencilCoeff`, `uniformKernelI`, `uniformGenVec`, symmetric banded Toeplitz representation `nonlocalStiffnessℝ_uniformKnots` via `TauCeti.toeplitzMatrix` (Theorem 2.3), repaired piecewise formulas `uniformKernelI_zero`, `uniformKernelI_one`, `uniformKernelI_of_two_le` (Remark 2.2, Eqs. (2.30)–(2.32)), and `nonlocalStiffnessℝ_uniformKnots_smallHorizonFracKernel`. |
| [`LimitingKernels.lean`](Papers/arxiv_2407_08988/LimitingKernels.lean) | 1210 | `infFracCoeff` (`1 / (2 * π)` at `α = 1`), `infFracKernelEntry`, `infStiffnessMatrix`, `tendsto_nonlocalStiffnessℝ_truncFracKernel_atTop` and `fourier_fracStiffness_eq_infStiffnessMatrix` (Theorem 2.2), `localStiffnessMatrix`, `boundaryJumpCorrection`, `nonlocalStiffnessℝ_smallHorizonFracKernel`, `nonlocalStiffnessΩ_smallHorizonFracKernel`, and `δ → 0⁺` convergence (Corollary 2.1 & Remark 2.1). |
| [`Conditioning.lean`](Papers/arxiv_2407_08988/Conditioning.lean) | 797 | Rayleigh sandwich comparing `localStiffnessMatrix y` to `Matrix.poissonTridiag N`, `posDef_localStiffnessMatrix`, Fried-type spectral condition bounds, two-sided $\Theta(m^{-1}) = \Theta(h_{\max})$ bounds on `minEigenvalue` for `boundaryGradedMesh`, and `uniformCondBound` / `nonuniformCondBound` (Section 3.1) across all four mesh families. |
| [`VariationalSchemes.lean`](Papers/arxiv_2407_08988/VariationalSchemes.lean) | 798 | `nonlocalCollar`, continuous strong-form predicates, `feExpansion`, `interiorMassMatrix` (bridged to `FiniteElement.p1MassMatrix` and `Matrix.poissonP1Mass`), `p1NodalInterpolant`, Galerkin variational-to-matrix equivalences and unique solvability, `weightedMassMatrix`, and `allenCahnStepMatrix` / `existsUnique_allenCahnTrajectory`. |
| [`Errata.lean`](Papers/arxiv_2407_08988/Errata.lean) | 734 | Machine-checked genuine-carrier counterexamples and verified repairs corresponding to the seven entries in `## Formalization Notes`. |

## Shared Upstream Carriers Reused

- **Interval subdivisions & splines**: `Order.IsIntervalSubdivision`, `Order.IsStrictIntervalSubdivision` (`PaperLib.Order.Interval.Subdivision`); `FreeKnotSpline.uniformKnots`, `FreeKnotSpline.hatBasis` (`PaperLib.NumericalAnalysis.Approximation.FreeKnotSpline`).
- **1D Lagrange finite elements & discrete spectral theory**: `FiniteElement.globalHatBasis`, `FiniteElement.p1Submodule`, `FiniteElement.p1MassMatrix`, `FiniteElement.p1StiffnessMatrix` (`PaperLib.NumericalAnalysis.FiniteElement.IntervalLagrange.GlobalSpace`); `Matrix.IsSymm.minEigenvalue`, `Matrix.IsSymm.maxEigenvalue`, `Matrix.PosDef.spectralCond` (`PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic`); `Matrix.poissonTridiag`, `Matrix.poissonP1Stiffness`, `Matrix.poissonP1Mass` (`PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson`).
- **Nonlocal PDEs, Fourier analysis, special functions & Toeplitz matrices**: `TauCeti.PDE.nonlocalOperator`, `TauCeti.PDE.nonlocalDirichletForm` (`PaperLib.Analysis.PDE.Nonlocal`); `MeasureTheory.bochnerFourier` (`PaperLib.Analysis.Fourier.BochnerPlancherel`); `Real.fracLaplacianConst`, `Real.integral_one_sub_cos_mul_div_rpow_Ioi` (`PaperLib.Analysis.SpecialFunctions.RieszMellin`); `Real.sineIntegral` (`PaperLib.Analysis.SpecialFunctions.SineIntegral`); `TauCeti.toeplitzMatrix` (`PaperLib.Analysis.PositiveDefinite.CaratheodoryToeplitz`).
