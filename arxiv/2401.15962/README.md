# An Implicit Staggered Algorithm for CPFEM-Based Analysis of Aluminum (`arXiv:2401.15962v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, constitutive equations, $[2/2]$ Padé logarithmic
strain analysis, 3D enhanced assumed strain (EAS) hexahedral patch-test formulation, and Aitken
dynamic relaxation algorithm from Pedro Areias, Charles dos Santos, Rui Melicio, and Nuno
Silvestre, *An implicit staggered algorithm for CPFEM-based analysis of aluminum*
(`arXiv:2401.15962v2`).

## Formalization Notes

Anchored to `main_preprint.tex` (`arXiv:2401.15962v2`, dated
2024-01-29). All items below refer exclusively to compiled text before `\end{document}` and are
backed by compiling Lean 4 results and counterexamples in
`Papers/arxiv_2401_15962/ErrataCounterexamples.lean`,
`Papers/arxiv_2401_15962/HenckyPadeAnalysis.lean`, and
`Papers/arxiv_2401_15962/DynamicRelaxation.lean`.

### 1. Per-system trial shear stress sign under multi-slip interaction (Section 3, below Eq. (17))

- **Source location (`arXiv:2401.15962v2`)**: `main_preprint.tex`, Section 3, line 412,
  immediately below Eq. (17):
  *"Trial $\tau_\alpha^\star$ is such that $\tau_\alpha^\star \Delta\gamma_{s+1}^\alpha \ge 0$,
  without sum on $\alpha$."*
- **Note**: While the un-summed sign inequality holds for single-slip systems ($m = 1$)
  and the summed plastic work against trial shear stresses is always nonnegative, elastic
  cross-coupling $\boldsymbol{P}_\beta \cdot \boldsymbol{M}_\alpha$ between distinct FCC slip
  systems can reverse the sign of a weakly loaded slip system's resolved shear stress relative to
  its trial shear stress during a finite backward-Euler step. Consequently, on an exact solution
  of both the decoupled backward-Euler flow law (Eq. (18)) and the full coupled
  flow–hardening system (Eqs. (27)–(28)), an individual slip system $\alpha$ can satisfy
  $\tau_\alpha^\star \Delta\gamma_{s+1}^\alpha < 0$.
- **Lean counterexample**: Using the paper's exact 12 FCC slip systems (Table 1), aluminum
  lattice elasticity matrix (Table 2(a)), aluminum visco-plastic and
  hardening parameters (Table 2(b): $\dot{\gamma}_0 = 0.001\,\mathrm{s}^{-1}$,
  $h_0 = 75\,\mathrm{MPa}$, $\xi_0 = 31\,\mathrm{MPa}$, $\xi_\infty = 63\,\mathrm{MPa}$,
  $q = 1.4$, $n = 30$), initial conditions $\boldsymbol{\varepsilon}_0^p = \boldsymbol{0}$ and
  $\xi_0^\alpha = \xi_0$, and time step $\Delta t = 10^{-3}\,\mathrm{s}$ (as in Figure 5(a)),
  slip system $7$ (`α = 6 : Fin 12`) achieves $\tau_7^\star \Delta\gamma_{s+1}^7 < 0$ at moderate
  total strain ($\Vert \boldsymbol{\varepsilon} \Vert \approx 0.0039$):
  - Decoupled flow-law solution (Eq. (18)):
    `Papers.arxiv_2401_15962.CrystalPlasticity.counterexample_flowLawResidual_eq_zero` and
    `Papers.arxiv_2401_15962.CrystalPlasticity.counterexample_trialShearStress_mul_slipIncrement_neg`.
  - Simultaneous solution of the full coupled system (Eqs. (27)–(28)) and fixed point
    of the staggered operator $\Xi_\star$:
    `Papers.arxiv_2401_15962.CrystalPlasticity.exists_coupled_aluminum_trialShearStress_mul_slipIncrement_neg` and
    `Papers.arxiv_2401_15962.CrystalPlasticity.exists_staggeredOp_fixedPoint_aluminum_trialShearStress_neg`.
- **Amended statements**:
  - Total trial-stress plastic work nonnegativity (summed over $\alpha$):
    `Papers.arxiv_2401_15962.CrystalPlasticity.sum_trialShearStress_mul_slipIncrement_nonneg`, proved from the identity
    `Papers.arxiv_2401_15962.CrystalPlasticity.sum_trialShearStress_mul_slipIncrement_eq`
    $\sum_\alpha \tau_\alpha^\star \Delta\gamma_{s+1}^\alpha = \sum_\alpha \tau_\alpha
    \Delta\gamma_{s+1}^\alpha + (\boldsymbol{\varepsilon}_{s+1}^p - \boldsymbol{\varepsilon}_s^p)
    \cdot \mathcal{C}(\boldsymbol{\varepsilon}_{s+1}^p - \boldsymbol{\varepsilon}_s^p) \ge 0$.
  - Single-slip ($m = 1$) exact sign preservation:
    `Papers.arxiv_2401_15962.CrystalPlasticity.singleSlip_trialShearStress_mul_slipIncrement_nonneg`.
  - Post-step resolved shear stress sign preservation on every individual system $\alpha$:
    `Papers.arxiv_2401_15962.CrystalPlasticity.resolvedShearStress_mul_slipIncrement_nonneg`
    ($\tau_\alpha \Delta\gamma_{s+1}^\alpha \ge 0$).

### 2. Sign typo in the 1D closed-form Padé error formula (Section 3, Eq. (35))

- **Source location (`arXiv:2401.15962v2`)**: `main_preprint.tex`, Section 3, Eq. (35),
  line 544:
  $$E_{[m,n]\log}^{1D} = \frac{1}{2}\left|[m/n]_{\log}(2\boldsymbol{E}) - \log[1 + 2\boldsymbol{E}]\right|.$$
- **Note**: In Eq. (30) and Eq. (34),
  $[m/n]_{\log}(y)$ denotes the Padé approximant to $\log(1 - y)$ (so $\log(1 + 2E)$ is
  approximated by $[m/n]_{\log}(-2E)$, as written on the left-hand side of Eq. (34)).
  In Eq. (35), the argument $2E$ is missing its leading minus sign, so the printed
  expression compares an approximant of $\log(1 - 2E)$ against $\log(1 + 2E)$ instead of
  computing the approximation error of $\frac{1}{2}\log(1 + 2E)$. In particular, at
  $E = \frac{1}{4}$ (well inside $|2E| < 1$), the printed quantity exceeds $\frac{1}{2}$ and
  violates the Kenney–Laub upper bound $E_{[2/2]\log}^{\max}(\frac{1}{4})$ of Eq. (34)
  depicted in Figure 3.
- **Lean counterexample**:
  - `Papers.arxiv_2401_15962.CrystalPlasticity.unrepaired_error1DPade22_exceeds_bound` (`HenckyPadeAnalysis.lean`),
    `Papers.arxiv_2401_15962.CrystalPlasticity.printed_error1DPade22_exceeds_half_at_quarter`, and
    `Papers.arxiv_2401_15962.CrystalPlasticity.printed_vs_repaired_error1DPade22_at_quarter`
    (`ErrataCounterexamples.lean`), showing at $E = \frac{1}{4}$ that the printed expression
    exceeds $\frac{1}{2}$ and strictly exceeds $E_{[2/2]\log}^{\max}(\frac{1}{4})$, whereas the
    repaired error is strictly less than $\frac{1}{500}$.
- **Formalized statement**: Replacing $2E$ with $-2E$ yields
  `Papers.arxiv_2401_15962.CrystalPlasticity.error1DPade22 e := (1 / 2) * |Real.padeLog22 (-2 * e) - Real.log (1 + 2 * e)|`,
  which coincides with $\left|\mathrm{henckyPade22}(e) - \frac{1}{2}\log(1 + 2e)\right|$
  (`Papers.arxiv_2401_15962.CrystalPlasticity.error1DPade22_eq_abs_henckyPade22_sub`) and satisfies
  $E_{[2/2]\log}^{1D}(e) \le E_{[2/2]\log}^{\max}(|e|)$ for all $|2e| < 1$
  (`Papers.arxiv_2401_15962.CrystalPlasticity.error1DPade22_le`).

### 3. Left-hand side print typo in the incompressible Hencky strain identity (Section 3, Eq. (36))

- **Source location (`arXiv:2401.15962v2`)**: `main_preprint.tex`, Section 3, Eq. (36):
  the left-hand side is printed as $\frac{1}{2}\log[-2\boldsymbol{E}]$, while the right-hand side is
  $\frac{1}{2}\operatorname{diag}(\log[2E_1 + 1], \log[2E_2 + 1], -\log[1 + 2E_1 + 2E_2 + 4E_1 E_2])$.
- **Note**: By Eq. (2) and the incompressibility relation Eq. (37), the Hencky strain is
  $\frac{1}{2}\log[2\boldsymbol{E} + \boldsymbol{I}]$ (as written in the accompanying text before
  Figure 4); the printed left-hand side $\frac{1}{2}\log[-2\boldsymbol{E}]$ is a minor typographic
  slip.
- **Formalized statement**: `Papers.arxiv_2401_15962.CrystalPlasticity.incompExactHencky` and
  `Papers.arxiv_2401_15962.CrystalPlasticity.incompPadeHencky` (`HenckyPadeAnalysis.lean`)
  formalize the intended expression $\frac{1}{2}\log[2\boldsymbol{E} + \boldsymbol{I}]$ matching the
  right-hand side of Eq. (36), proving zero trace
  (`Papers.arxiv_2401_15962.CrystalPlasticity.trace_incompExactHencky`) and the global Frobenius
  error maximum over $[-0.25, 0.65]^2$ attained at $(0.65, 0.65)$ with absolute error in
  $(0.0257, 0.0258)$ (`Papers.arxiv_2401_15962.CrystalPlasticity.incompPadeErrorFrob_le_corner`,
  `Papers.arxiv_2401_15962.CrystalPlasticity.incompPadeErrorFrob_corner_bounds`) and relative error
  in $(2.52\%, 2.53\%)$ (`Papers.arxiv_2401_15962.CrystalPlasticity.incompPadeRelError_corner_bounds`).

### 4. Unclipped Aitken weight range and Algorithm 1 stopping index (Section 5, Eqs. (48)–(50), Algorithm 1)

- **Source location (`arXiv:2401.15962v2`)**: `main_preprint.tex`, Section 5, text below Eq. (48)
  states $\omega_i \in ]0, 2[$, while Eq. (50) and Algorithm 1 step 7.4 define the unclipped Aitken
  update $\omega_i = \omega_{i-1}\bigl[1 + \frac{(\boldsymbol{r}_{i-1}-\boldsymbol{r}_i)\cdot\boldsymbol{r}_i}{(\boldsymbol{r}_{i-1}-\boldsymbol{r}_i)\cdot(\boldsymbol{r}_{i-1}-\boldsymbol{r}_i)}\bigr]$.
  Additionally, the loop header at Algorithm 1 step 7 (line 860) writes
  $\|\boldsymbol{r}_{i+1}\| \le \varepsilon \|\boldsymbol{r}_0\|$, whereas step 7.3 tests
  $\|\boldsymbol{r}_i\| \le \varepsilon \|\boldsymbol{r}_0\|$ immediately after computing
  $\boldsymbol{r}_i$ at step 7.2.
- **Note**: Without explicit clamping, Eq. (50) can produce weights outside $]0, 2[$ even for
  contractive affine operators (while still attaining exact two-step convergence on affine maps).
  For termination, step 7.3 ($\|\boldsymbol{r}_i\| \le \varepsilon \|\boldsymbol{r}_0\|$) is the
  consistent stopping test for the residual computed at step 7.2.
- **Formalized statement**: In `Papers/arxiv_2401_15962/DynamicRelaxation.lean`,
  `Papers.arxiv_2401_15962.CrystalPlasticity.aitkenOmega` and
  `Papers.arxiv_2401_15962.CrystalPlasticity.dynamicRelaxIter` formalize the unclipped Aitken
  update of Eq. (50) and the step 7.3 stopping test $\|\boldsymbol{r}_i\| \le \varepsilon \|\boldsymbol{r}_0\|$.
  `Papers.arxiv_2401_15962.CrystalPlasticity.dynamicRelaxIter_omega_eq_four` exhibits an affine
  witness reaching $\omega_1 = 4 \notin ]0, 2[$,
  `Papers.arxiv_2401_15962.CrystalPlasticity.dynamicRelaxIter_affine_two_xi_all` proves exact
  two-step convergence on affine operators, and
  `Papers.arxiv_2401_15962.CrystalPlasticity.tendsto_relaxedIter_fixedPoint` proves geometric
  convergence on contractions under explicit bounded-weight hypotheses.

## Source & Attribution

- **Title**: An implicit staggered algorithm for CPFEM-based analysis of aluminum
- **Authors**: Pedro Areias, Charles dos Santos, Rui Melicio, and Nuno Silvestre
- **Copyright**: Copyright © 2024 Pedro Areias, Charles dos Santos, Rui Melicio, and Nuno
  Silvestre (retained under the Creative Commons Attribution 4.0 International License)
- **Source**: [https://arxiv.org/abs/2401.15962](https://arxiv.org/abs/2401.15962)
  (`arXiv:2401.15962v2`, dated 2024-01-29; compiled LaTeX source
  `main_preprint.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (full legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided under CC BY 4.0 without warranties of
  any kind; see Section 5 (Disclaimer of Warranties and Limitation of Liability) of the CC BY 4.0
  legal code at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (the `.lean` modules under
  `Papers/arxiv_2401_15962/`, `Papers/arxiv_2401_15962.lean`, and the accompanying `README.md`)
  is an AI-generated adaptation derived from the source preprint, translating
  and formally verifying its mathematical definitions, constitutive relations, analytical bounds,
  and algorithmic properties in Lean 4. No endorsement by or affiliation with the original authors
  or copyright holders is implied.

## Scope

- **Formalized scope**: Covers the mathematical formulation and analytical properties in
  Sections 2–5 of `arXiv:2401.15962v2`:
  1. FCC single-crystal slip geometry, Voigt stress/strain isomorphism, $\mathrm{SO}(3)$
     orientation rotations, cubic elasticity positive definiteness (Born criteria) and compliance
     inverse, visco-plastic flow law, and Kröner–Lee elastic update (Section 2 and Section 3).
  2. Backward-Euler constitutive integration: exact Fréchet Jacobian, unconditional invertibility
     of the Newton Jacobian via symmetric positive definiteness of $\mathcal{C} J_{\varepsilon_p}$,
     global existence and uniqueness of the flow-law root via a strictly convex coercive
     variational potential, Sherman–Morrison closed-form solvability and singularity boundary of
     the backward-Euler hardening linear system, active-system linearization, and equivalence with
     fixed points of the staggered operator $\Xi_\star$ (Section 3 and Section 5).
  3. Reusable scalar and Banach-algebra $[2/2]$ Padé logarithm theory
     (`PaperLib.NumericalAnalysis.Approximation.PadeLog`), proving 4th-order contact at
     $x = 1$, strict error monotonicity, the Kenney–Laub (1989) norm error bound in arbitrary
     complete real normed algebras with $\|1\| = 1$, and the Fréchet derivative of the $[2/2]$
     Padé Hencky strain; plus power-conjugate second Piola–Kirchhoff stress, the material tangent
     modulus chain rule, $3 \times 3$ matrix positive definiteness and symmetry preservation, and
     the exact global maximum of the incompressible Frobenius approximation error on
     $[-0.25, 0.65]^2$ confirming the reported $0.0258$ absolute and $2.52\%$ relative bounds
     (Section 3).
  4. Green–Lagrange strain objectivity and first variation, the 12-mode 3D hexahedral EAS
     parent-domain shape matrix with full column rank on $[-1, 1]^3$, a priori Simo–Rifai /
     Andelfinger–Ramm constant-stress patch-test orthogonality (and sharpness counterexample when
     the $\overline{J}/J$ factor is omitted), weak form, and Schur-complement static condensation
     of the block Newton tangent system (Section 4).
  5. Implicit staggered composition operator $\Xi_\star$, Aitken dynamic relaxation parameter
     $\omega_i$ characterized as the unique secant least-squares minimizer in any real inner
     product space, full Algorithm 1 state machine, exact 2-step convergence on affine operators,
     parameter-range boundary witnesses, geometric convergence under bounded relaxation on
     contractions, and drift comparison against single-pass uncoupled staggering (Section 5).
- **Outside scope**: Empirical finite-element simulations, SimPlas/AceGen Fortran code generation
  benchmarks, single-crystal cylinder localization meshes, and polycrystalline texture contour
  plots in Sections 3, 5, and 6 (Figures 5–13) are computational experiments rather than
  mathematical theorems and are not formalized.

## Module Structure

| Module | Paper Section(s) | Key Contents |
|:--- |:--- |:--- |
| `PaperLib.NumericalAnalysis.Approximation.PadeLog` | Section 3 (Eqs. (30)–(34)) | Scalar and Banach-algebra $[2/2]$ Padé logarithm, 4th-order contact at $x = 1$, Kenney–Laub (1989) norm bound, Fréchet derivative of Hencky Padé approximant |
| `Papers.arxiv_2401_15962.CrystalPlasticity` | Section 2 (Tables 1–2, Eqs. (1)–(15)), Section 3 (Eqs. (39)–(41)) | 12 FCC slip systems, traceless symmetric Schmid tensors, Voigt isomorphism, $\mathrm{SO}(3)$ orientation matrix, Born stability and inverse of $\mathcal{C}$, visco-plastic slip law derivative, Kröner–Lee step |
| `Papers.arxiv_2401_15962.ConstitutiveIntegration` | Section 3 (Eqs. (16)–(28)), Section 5 (Eq. (47)) | Backward-Euler flow residual and exact Newton Jacobian, SPD of $\mathcal{C} J_{\varepsilon_p}$, global existence/uniqueness of flow-law root, Sherman–Morrison hardening solution and $q > 1$ singularity boundary, active-system linear system, coupled staggered fixed-point bridge |
| `Papers.arxiv_2401_15962.HenckyPadeAnalysis` | Section 3 (Eqs. (29)–(38), Figs. 3–4) | Power-conjugate second Piola–Kirchhoff stress, material tangent modulus chain rule, $3 \times 3$ Padé Hencky strain symmetry/positivity/derivative and Kenney–Laub bound, incompressible principal-strain global maximum ($0.02575$, $2.52\%$) on $[-0.25, 0.65]^2$ |
| `Papers.arxiv_2401_15962.EASFiniteElement` | Section 4 (Eqs. (42)–(46)) | Green–Lagrange objectivity and first variation, 12-mode EAS shape matrix linear independence, constant-stress patch-test orthogonality over $[-1, 1]^3$ and unscaled counterexample, weak form, block Newton static condensation |
| `Papers.arxiv_2401_15962.DynamicRelaxation` | Section 5 (Eqs. (47)–(50), Algorithm 1) | Staggered operator $\Xi_\star$, Aitken secant least-squares optimality, Algorithm 1 state machine, exact 2-step affine convergence, $\omega_i$ range witnesses, geometric contraction convergence, uncoupled drift comparison |
| `Papers.arxiv_2401_15962.ErrataCounterexamples` | Section 3 (line 412, Eq. (35)) | FCC aluminum decoupled and full coupled counterexamples to per-system trial-stress sign inequality, repaired summed and single-slip work inequalities, and counterexample/repair for Eq. (35) |
| `Papers.arxiv_2401_15962` | Umbrella | Re-exports all paper modules and `PadeLog` |
