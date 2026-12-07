# Residues in Partial Fraction Decomposition Applied to Pole Sensitivity Analysis and Root Locus Construction (`arXiv:2410.16518v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Davide Tebaldi and Roberto Zanasi, *"Residues in Partial Fraction Decomposition Applied to Pole Sensitivity Analysis and Root Locus Construction"* (`arXiv:2410.16518v1`).

## Formalization Notes

The notes below record three statement discrepancies identified during the formalization of Davide Tebaldi and Roberto Zanasi, *"Residues in Partial Fraction Decomposition Applied to Pole Sensitivity Analysis and Root Locus Construction"* (`arXiv:2410.16518v1`, compiled LaTeX source `2024_Variazioni_Parametriche.tex`). Each item cites the exact compiled location, explains the mathematical discrepancy, gives a compiling Lean 4 counterexample on genuine carriers satisfying all standing assumptions of the paper, and identifies the repaired Lean theorem.

---

### 1. Complex Phase in the Balanced-Product Identity for Multiple Poles (Property 1)

- **Source location**: `arXiv:2410.16518v1`, Section III-A (`2024_Variazioni_Parametriche.tex`, Property 1, proof Eqs. (11)–(12), lines 375–389).
- **Note**: In the proof of Property 1 for a pole $p_j$ of multiplicity $r_j(p_j) > 1$, the paper writes that the local root displacements $dp_h$ satisfy
  $$\prod_{p_h = p_j} dp_h = (-1)^{r_j - 1} |dp_j|^{r_j} \qquad\text{and}\qquad \frac{|dp_j|^{r_j}}{dK} = -\bar{k}_{j, r_j}.$$
  In fact, Vieta's identity applied to $(s - p_j)^{r_j} Q(s) + dK\,N(s) = 0$ yields
  $$\prod_{p_h = p_j} dp_h = (-1)^{r_j - 1} \bar{k}_{j, r_j}\, dK + o(dK),$$
  whose complex argument equals $\arg((-1)^{r_j - 1} \bar{k}_{j, r_j}\, dK)$ rather than $(-1)^{r_j - 1}$ times a nonnegative real number whenever $\bar{k}_{j, r_j}\, dK$ is not a positive real number. Taking $G(s) = 1/s^2$ ($p_1 = 0$, $r_1 = 2$, $\bar{k}_{1, 2} = 1$) and any real increment $dK > 0$, the perturbed roots $s_{1, 2} = \pm i\sqrt{dK}$ of $s^2 + dK = 0$ satisfy
  $$(s_1 - 0)(s_2 - 0) = dK = +|s_1 - 0|^2 \ne -|s_1 - 0|^2 \qquad\text{and}\qquad \frac{|s_1 - 0|^2}{dK} = 1 \ne -1 = -\bar{k}_{1, 2}.$$
- **Lean counterexample**: `PoleSensitivity.errata_property1_prod_sign_counterexample` in [`PoleSensitivity.lean`](Papers/arxiv_2410_16518/PoleSensitivity.lean), constructed on the genuine open-loop plant `⟨1, X ^ 2⟩ : FeedbackPlant`.
- **Amended formalization**: Taking complex norms directly in the exact algebraic displacement identity `PoleSensitivity.multiple_pole_displacement_eq` eliminates the complex phase and yields the exact fractional-power modulus law `PoleSensitivity.multiple_pole_norm_ratio_eq` and the divergence $\left|\frac{dp_j}{dK}\right| \to \infty$ as $K \to K_0$ ($K \ne K_0$) in `PoleSensitivity.poleSensitivity_multiplePole_tendsto_atTop`.

---

### 2. Connection-Parameter Squaring in Multi-Port Power-Oriented Graphs with Cycles (Property 2(b))

- **Source location**: `arXiv:2410.16518v1`, Section V (`2024_Variazioni_Parametriche.tex`, Property 2(b), lines 924 and 941–948).
- **Note**: Property 2(b) states without structural hypotheses on the interconnection graph that the squared forms $h_i^2$ of all connection parameters appear linearly (affinely) within the characteristic polynomial $\Delta(s, \mathbf{h})$. While this holds unconditionally for all dynamic and static parameters (`pogCharPoly_linear_in_dynamic`, `pogCharPoly_linear_in_static`), for all 3-port skew-symmetric Power-Oriented Graph (POG) networks (`pogCharPoly_linear_in_sq_fin3`), and for any $m$-port POG network admitting a diagonal sign involution reversing the coupling edge while fixing all remaining couplings (`pogCharPoly_linear_in_sq_of_signFlip`, which covers all tree and series-parallel interconnections including the 2-port DC motor), it can fail when $m \ge 4$ and the interconnection graph contains a cycle of length $\ge 4$ with nonzero couplings. In a 4-port unit POG network ($L_i = R_i = 1$) with skew-symmetric couplings $J_{01} = k$ and $J_{12} = J_{23} = J_{30} = 1$, the determinant expansion gives
  $$\Delta(s, k) = (s + 1)^4 + (k^2 + 3)(s + 1)^2 + (k - 1)^2,$$
  which contains the nonzero odd linear term $-2k$ and is therefore not an affine function of $k^2$.
- **Lean counterexample**: `PoleSensitivity.cyclePog4`, `PoleSensitivity.cyclePog4_charPoly`, and `PoleSensitivity.errata_property2_cycle_counterexample` in [`PhysicalSystems.lean`](Papers/arxiv_2410_16518/PhysicalSystems.lean), constructed on a genuine 4-port skew-symmetric `PogNetwork 4`.
- **Amended formalization**: `PoleSensitivity.pogCharPoly_linear_in_sq_of_signFlip` establishes affine dependence on $k^2$ under the sharp diagonal sign-involution hypothesis, `PoleSensitivity.pogCharPoly_linear_in_sq_fin3` establishes it unconditionally for $m = 3$, and `PoleSensitivity.poleSensitivity_param_general` establishes Theorem 2 (`dp_j / dh_i = -\tilde{k}_{ji}`) for general polynomial parameter dependence without requiring $k^2$-linearity.

---

### 3. Monic-Denominator Normalization in the Algebraic Cover-Up Residue Formula (Theorem 1, Theorem 2, and DC Motor Case Study)

- **Source location**: `arXiv:2410.16518v1`, Sections III and V (`2024_Variazioni_Parametriche.tex`: Eq. (1) for the open-loop transfer function, Eq. (2) for the monic cover-up residue, the incremented characteristic polynomial factorization, Theorem 1's pole-velocity formula, Theorem 2, and the DC motor characteristic determinant in Section V; lines 238–251, 283–294, 307–312, 967–984, 1070–1112).
- **Note**: The algebraic cover-up formula $\bar{k}_j = N(p_j) / \prod_{h \ne j} (p_j - p_h)$ in Eq. (2) and the monic factorization $\Delta(s, K) + dK\,N(s) = \prod_{h=1}^n (s - p_h - dp_h)$ assume that the denominator polynomial $\Delta(s)$ is monic (leading coefficient $1$). Whenever $\Delta(s) = a \prod_{h=1}^n (s - p_h)$ has leading coefficient $a \ne 1$ — for example in a feedback plant with $\deg N = \deg D$ and $1 + K \ne 1$, or in the DC electric motor $\Delta(s) = (Ls + R)(Js + b) + K_e^2$ whenever $LJ \ne 1$ (including the paper's Section V benchmark where $L = 0.005$ and $J = 0.010$, giving $LJ = 5 \cdot 10^{-5} \ne 1$) — the derivative $\Delta_s(p_j)$ carries an extra factor of $a$, so the true simple-pole residue is
  $$\frac{N(p_j)}{\Delta_s(p_j)} = \frac{1}{a}\,\frac{N(p_j)}{\prod_{h \ne j} (p_j - p_h)},$$
  and omitting $1/a$ rescales the pole velocity $dp_j / dK$ or $dp_j / dh_i$ by $a$.
- **Lean counterexamples**:
  - `PoleSensitivity.errata_theorem1_nonmonic_counterexample` in [`PoleSensitivity.lean`](Papers/arxiv_2410_16518/PoleSensitivity.lean), on the genuine feedback plant `⟨X ^ 2, (X + 1) * (X + 2)⟩ : FeedbackPlant` at $K_0 = 1$ ($\Delta(s, 1) = 2s^2 + 3s + 2$, leading coefficient $2$).
  - `PoleSensitivity.errata_dcMotor_nonmonic_counterexample` in [`PhysicalSystems.lean`](Papers/arxiv_2410_16518/PhysicalSystems.lean), on the genuine `DcMotorParams` instance `⟨2, 8, 1, 1, 2⟩` ($\Delta(s) = (2s + 8)(s + 1) + 4 = 2(s + 2)(s + 3)$, leading coefficient $LJ = 2$).
- **Amended formalization**: `PoleSensitivity.simplePoleResidue` defines the unnormalized simple-pole residue $N(z) / D'(z)$, `PoleSensitivity.simplePoleResidue_eq_coverUpResidue_div` relates it to the monic cover-up residue via division by the leading coefficient $a$, and `PoleSensitivity.poleSensitivity_simplePole_general` and `PoleSensitivity.poleSensitivity_param_general` establish Theorems 1 and 2 for arbitrary (possibly non-monic) characteristic polynomials, alongside the monic specializations `poleSensitivity_simplePole_monic` and `poleSensitivity_param_monic` carrying the explicit monic factorization hypothesis.

## Source & Attribution

- **Title**: *Residues in Partial Fraction Decomposition Applied to Pole Sensitivity Analysis and Root Locus Construction*
- **Authors**: Davide Tebaldi and Roberto Zanasi
- **Copyright**: Copyright © 2024 Davide Tebaldi and Roberto Zanasi (retained by the original authors under the terms of CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2410.16518> (`arXiv:2410.16518v1`, submitted 2024-10-21; DOI: `10.1109/LCSYS.2024.3511995`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/>
- **Legal Code & Disclaimer of Warranties**: <https://creativecommons.org/licenses/by/4.0/legalcode> — the source work and this adaptation are provided as-is without warranties of any kind (see Section 5 of the CC BY 4.0 legal code).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-2410.16518.lean` and `Papers/arxiv-2410.16518/*.lean`), together with `README.md`, is an AI-generated adaptation translated from the `arXiv:2410.16518v1` LaTeX preprint (`2024_Variazioni_Parametriche.tex`) into Lean 4.
- **Non-Endorsement Notice**: No endorsement by or affiliation with Davide Tebaldi, Roberto Zanasi, or IEEE is implied.

## Mathematical Scope

- **Formalized scope**: All mathematical definitions, theorems, properties, stabilized root-locus difference equations, local and global convergence estimates, Power-Oriented Graph (POG) parametric structure results, and analytical case studies in **Sections I–V** of `arXiv:2410.16518v1`.
- **Outside formal scope**: Empirical MATLAB `rlocus` execution-time comparisons (`Fig. 3`), finite-precision numerical trajectory plots (`Figs. 2 and 4`), and commented-out draft passages in the source `.tex` file.
- **Source discrepancies & adjusted formulations**: Three statements in the preprint omit boundary assumptions (monic normalization in the algebraic cover-up residue formula, complex phase in the multiple-pole balanced-product identity, and absence of even-length cycles in connection-parameter squaring for multi-port POG networks). All three are formalized under sharp hypotheses alongside compiling Lean counterexamples on genuine carriers; see `## Formalization Notes`.

## Module Overview & Source Correspondence

All declarations live in `namespace Papers.arxiv_2410_16518.PoleSensitivity` and are re-exported by [`Papers.arxiv_2410_16518`](Papers/arxiv_2410_16518/).

| Module | Source Section(s) | Key Formalized Objects & Results |
|:--- |:--- |:--- |
| [`PartialFractions.lean`](Papers/arxiv_2410_16518/PartialFractions.lean) | Sections II–III (Eqs. (1)–(2), characteristic equation, Def. 1) | `FeedbackPlant`, `HasPoleSensitivity`, `coverUpResidue`, `simplePoleResidue`, `simplePoleResidue_eq_coverUpResidue_div`, `partial_fraction_poly_identity`, `partial_fraction_simple`, `cauchy_circleIntegral_simplePole` |
| [`PoleSensitivity.lean`](Papers/arxiv_2410_16518/PoleSensitivity.lean) | Section III (Thm. 1, Prop. 1, numerical case study) | `poleSensitivity_simplePole_general`, `exists_simplePoleBranch_closedLoop`, `poleSensitivity_simplePole_monic`, `multiplePoleResidue`, `multiple_pole_displacement_eq`, `multiple_pole_norm_ratio_eq`, `poleSensitivity_multiplePole_tendsto_atTop`, `caseStudyPlant`, `caseStudyPlant_velocity_0_pole1`–`3`, `errata_theorem1_nonmonic_counterexample`, `errata_property1_prod_sign_counterexample` |
| [`RootLocusAlgorithm.lean`](Papers/arxiv_2410_16518/RootLocusAlgorithm.lean) | Section IV (Alg. 1, stabilized difference equation, `G₁`–`G₁₀`) | `rootLocusStep`, `rootLocusStepUnstabilized`, `rootLocusIter`, `rootLocusStep_sub_root_eq`, `rootLocusStep_zero_fixedPoint_iff`, `rootLocusStep_quadratic_error`, `rootLocusStep_contraction`, `rootLocusIter_global_error`, `benchmarkPlant1`–`10`, `stabilizingCompPlant` |
| [`PhysicalSystems.lean`](Papers/arxiv_2410_16518/PhysicalSystems.lean) | Section V (Prop. 2, Thm. 2, DC motor case study) | `ParamPlant`, `PogNetwork`, `pogCharPoly_linear_in_dynamic`, `pogCharPoly_linear_in_static`, `pogCharPoly_linear_in_sq_of_signFlip`, `pogCharPoly_linear_in_sq_fin3`, `poleSensitivity_param_general`, `poleSensitivity_pog_storage`, `poleSensitivity_pog_dissipation`, `poleSensitivity_pog_connection`, `DcMotorParams`, `DcMotorParams.masonDet_eq`, `dcMotorBenchmark`, `dcMotorBenchmark_poles`, `cyclePog4_charPoly`, `errata_property2_cycle_counterexample`, `errata_dcMotor_nonmonic_counterexample` |
