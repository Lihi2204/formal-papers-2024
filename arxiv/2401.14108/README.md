# Travelling Waves in Nonlinear Magneto-Inductive Lattices (`arXiv:2401.14108v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, theorems, remarks, and analytical
examples of **arXiv:2401.14108v1** (*Travelling waves in nonlinear magneto-inductive lattices*,
M. Agaoglou, M. Fečkan, M. Pospíšil, V. M. Rothos, and H. Susanto), proved **under standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2401_14108`.

## Formalization Notes

During the Lean 4 formalization of `arXiv:2401.14108v1` (*Travelling waves in nonlinear
magneto-inductive lattices*, M. Agaoglou, M. Fečkan, M. Pospíšil, V. M. Rothos, and H. Susanto;
compiled source `P3.tex`), five localized statement or intermediate
formula discrepancies were identified. None of these affect the main existence theorems (Lemma 1,
Lemma 2, Theorem 1, Theorem 2, Theorem 3, or Theorem 4), and each is accompanied by a verified
standing-assumption witness on genuine `PeriodicWiener` carriers in
`Papers/arxiv_2401_14108/DiscrepancyWitnesses.lean` and `Papers/arxiv_2401_14108/ResonantExamples.lean`.

---

### 1. Zero-Mode Subtraction in the Derivative Norm Display (Lemma 2 Proof, `P3.tex` line 192)

- **Source (`arXiv:2401.14108v1`, `P3.tex` line 192)**: In the proof of Lemma 2, the intermediate
  display writes $\|U'\| = \|U\|_1$ and $\|U''\| = \|U\|_2$ for $U \in Z$.
- **Observation**: Because differentiation annihilates the $k = 0$ Fourier mode $c_0$, the exact
  weighted Wiener norms satisfy $\|U'\|_0 = \|U\|_1 - |c_0|$ and $\|U''\|_0 = \|U\|_2 - |c_0|$
  (`PeriodicWiener.norm_deriv1CLM_eq`, `PeriodicWiener.norm_deriv2CLM_eq`). Only the upper bounds
  $\|U'\|_0 \le \|U\|_1$ and $\|U''\|_0 \le \|U\|_2$ (`PeriodicWiener.norm_deriv1CLM_le`,
  `PeriodicWiener.norm_deriv2CLM_le`) are used in the remainder of the proof, so Lemma 2 holds
  verbatim (`lemma_two`).
- **Lean witness**: `Papers.arxiv_2401_14108.erratum_lemma_two_deriv_norm_counterexample`
  evaluates $U(z) = 1 + \cos z \in Z$ at the canonical standing parameters, showing
  $\|U'\|_0 = 1 \ne 2 = \|U\|_1$ and $\|U''\|_0 = 1 \ne 2 = \|U\|_2$.

---

### 2. Fifth-Order $\varepsilon = 0$ Slice in the Reduced Bifurcation Remainder (Equation (36), `P3.tex` lines 653, 658)

- **Source (`arXiv:2401.14108v1`, `P3.tex` lines 653 and 658)**: Equation (36) writes the
  remainder of the reduced planar bifurcation map after its cubic jet as
  $\varepsilon O(\|(x, y, \varepsilon)\|^2)$, which vanishes identically along the $\varepsilon = 0$
  slice.
- **Observation**: Eliminating $U_2(U_1, 0)$ beyond quadratic order generates a nonzero fifth-order
  resonant term $12 \mu_{2k_0}^2 \mu_{3k_0} x (x^2 + y^2)^2$ at $\varepsilon = 0$ (where
  $\mu_m = (1 - \delta_m)/\delta_m$). Replacing the remainder bound by the natural two-scale
  estimate $O(\|(x, y)\|^4 + |\varepsilon|(\|(x, y)\|^2 + |\varepsilon|^2))$
  (`exists_bifurcationMap_sub_jet_bound`) preserves all rescaled blow-up limits
  (38), (40), and (42) and leaves Theorems 2, 3, and 4 unchanged.
- **Lean witness**: `Papers.arxiv_2401_14108.erratum_bif2_eps_zero_remainder_counterexample`
  proves at $\gamma = 1/10$, $\lambda = 12/(37\sqrt{2})$, $\omega = \sqrt{37}/5$, $p = \pi/4$,
  $k_0 = 1$, and $h(z) = \cos z$ that no constant $C$ satisfies
  $\|\mathrm{bifurcationMap}(x, y, \varepsilon) - \mathrm{bifurcationJet}(x, y, \varepsilon)\| \le C |\varepsilon| \|(x, y, \varepsilon)\|^2$
  near $((0, 0), 0)$.

---

### 3. Coordinate-Axis Roots in the Slope Reduction of Equation (49) (Remark 3.1, `P3.tex` line 816)

- **Source (`arXiv:2401.14108v1`, `P3.tex` line 816)**: In the derivation of the slope formula
  $x = q_{1,2} y$ for $\widetilde{a} x + \widetilde{b} y + x(x^2 + y^2) = 0$,
  $\widetilde{c} x + \widetilde{d} y + y(x^2 + y^2) = 0$, the text notes that $y = 0$ whenever
  $x = 0$ and vice versa, and divides by $x$ and $y$ with $2\widetilde{c}$ in the denominator of
  $q_{1,2}$.
- **Observation**: When $\widetilde{c} = 0$ and $\widetilde{a} < 0$ (which is compatible with the
  strict saddle condition (44), $\widetilde{a}\widetilde{d} - \widetilde{b}\widetilde{c} < 0$,
  when $\widetilde{d} > 0$), $(\pm\sqrt{-\widetilde{a}}, 0)$ are genuine nontrivial roots on the
  $x$-axis (`planarCubicMap_axis_x_root`), and symmetrically $(0, \pm\sqrt{-\widetilde{d}})$ when
  $\widetilde{b} = 0$ and $\widetilde{d} < 0$. Using a radial eigenvector parameterization in
  `PlanarCubic.lean` (`saddleCubicRoot_spec`, `fourCubicRoots_spec`) handles both generic
  ($\widetilde{b}, \widetilde{c} \ne 0$) and coordinate-axis cases uniformly without extra
  hypotheses in `theorem_four`, `remark_two_1_con2`, or `remark_two_1_con3`, while matching
  $(q_2 y_{1,2}, y_{1,2})$ whenever $\widetilde{c} \ne 0$ (`saddleCubicRoot_eq_remarkTwo`).
- **Lean witness**: `Papers.arxiv_2401_14108.erratum_remark_two_axis_root_and_aMinus_typo` (part 1)
  exhibits a pure second-harmonic forcing $h_{\mathrm{axis}} \in X$ at the canonical simple
  resonance satisfying $(\mu_1, \nu_1) = (0, 0)$, condition (44) ($-4 < 0$), $\widetilde{c} = 0$,
  $\widetilde{a} = -25/148 < 0$, and root $(\sqrt{25/148}, 0) \ne (0, 0)$.

---

### 4. Missing $\delta_{2k_0}^2$ Factor in the Upper Inequality of Equations (52) and (71) (Remark 3.1, `P3.tex` line 840; Example 4, lines 1038–1043)

- **Source (`arXiv:2401.14108v1`, `P3.tex` line 840 and lines 1038–1043)**: Condition (52)
  is written as
  $0 < \delta_{2k_0}^2(4\mu_0^2 + \gamma^2 \omega^2 k_0^2) - 4(\mu_{2k_0}^2 + \nu_{2k_0}^2) < 4\mu_0^2$
  to ensure $0 < (\widetilde{a} - \widetilde{d})^2 + 4\widetilde{b}\widetilde{c} < (\widetilde{a} + \widetilde{d})^2$,
  and Example 4 (Equation (71)) substitutes the benchmark parameters into this inequality to obtain
  the upper cutoff $|\mu_0| < \frac{\sqrt{11940227/74}}{1400}$.
- **Observation**: Because $\widetilde{a} + \widetilde{d} = \pm 4\mu_0 / \upsilon$ while
  $\widetilde{a}\widetilde{d} - \widetilde{b}\widetilde{c} = \mathrm{disc} / (\delta_{2k_0}^2 \upsilon^2)$,
  we have
  $$(\widetilde{a} - \widetilde{d})^2 + 4\widetilde{b}\widetilde{c}
    = \frac{4}{\upsilon^2}\left(\frac{4(\mu_{2k_0}^2 + \nu_{2k_0}^2)}{\delta_{2k_0}^2} - \gamma^2 \omega^2 k_0^2\right),$$
  which is independent of $\mu_0$. Positivity of $(\widetilde{a} - \widetilde{d})^2 + 4\widetilde{b}\widetilde{c}$
  is therefore equivalent to
  $\delta_{2k_0}^2(4\mu_0^2 + \gamma^2 \omega^2 k_0^2) - 4(\mu_{2k_0}^2 + \nu_{2k_0}^2) < 4\delta_{2k_0}^2 \mu_0^2$,
  i.e., $4(\mu_{2k_0}^2 + \nu_{2k_0}^2)/\delta_{2k_0}^2 > \gamma^2 \omega^2 k_0^2$.
  - When $|\delta_{2k_0}| < 1$, the unscaled inequality $< 4\mu_0^2$ is too weak to imply real
    slopes $q_{1,2}$ or nontrivial roots.
  - When $|\delta_{2k_0}| > 1$ (as in Example 4, where $\delta_2 = -123/25$), the unscaled bound
    imposes an artificial upper bound on $|\mu_0|$; under the scaled condition (`5000 / 15129 > 37 / 2500`,
    `example_four_repaired_con3_holds`), all five small branches persist for every
    $|\mu_0| > \sqrt{11940227}/12300$ with $\varepsilon \mu_0 > 0$ (`remark_two_1_con3`,
    `example_four_con3`), while `example_four_literal_con3_iff_mu0_2` also records the exact
    algebraic equivalence with Equation (71).
- **Lean witnesses**:
  - `Papers.arxiv_2401_14108.erratum_remark_two_con3_unscaled_bound_counterexample` constructs a
    genuine simple-resonance configuration ($\gamma = \sqrt{7}$, $\lambda = 3/8$,
    $\omega = 2/\sqrt{7}$, $p = \pi$, $k_0 = 1$, $h(z) = 2 + \frac{1}{2}\cos 2z \in X$,
    $\delta_2 = 3/7$, $\sigma = -1$) satisfying all standing assumptions and literal condition (52)
    ($0 < 671/196 < 16$ and $\sigma \mu_0 / \upsilon = -3/4 < 0$), yet having
    $(\widetilde{a} - \widetilde{d})^2 + 4\widetilde{b}\widetilde{c} = -671/256 < 0$ and $(0, 0)$ as
    the unique root of `planarCubicMap`.
  - `Papers.arxiv_2401_14108.erratum_example_four_mu0_2_five_solutions_at_one` proves at
    $\mu_0 = 1 > \frac{\sqrt{11940227/74}}{1400}$ in Example 4 that five pairwise distinct small
    travelling-wave solutions exist for small $\varepsilon = s^2 > 0$.

---

### 5. Untilded $c$ Typography in $a_-$ (Equation (55), `P3.tex` lines 865–866)

- **Source (`arXiv:2401.14108v1`, `P3.tex` lines 865–866)**: In the polynomial formula for
  $a_-(r_1, q, \widetilde{b}, \widetilde{c}, \upsilon)$ following Equation (55), two factors are
  typeset as untilded $c$ rather than $\widetilde{c}$:
  $c(-\widetilde{b} + (\widetilde{b} + 5\widetilde{c})q^2 + 3\widetilde{c} q^4)\upsilon^2 + 4 r_1 (q(\widetilde{b} + c(5 + 2q^2))\upsilon + 4 r_1)$.
- **Observation**: Matching $a_+$ on lines 862–863, substituting $y^2 = (-\widetilde{c}\upsilon q - 2(r_1 - \mu_0))/(\upsilon(1 + q^2))$ into Equation (54) yields $\widetilde{c}$ in both positions (`remarkTwoAMinus`, `planarCubicJacDet_mu0_minus_eq`).
- **Lean witness**: `Papers.arxiv_2401_14108.erratum_remark_two_axis_root_and_aMinus_typo` (part 2)
  verifies on the Example 4 driving profile $h(z) = 2\cos 2z - 2\sin 2z$ ($\mu_0 = 0$) that the
  tilded polynomial `remarkTwoAMinus` equals `planarCubicJacDet`, whereas substituting untilded
  $c = \widetilde{c}\upsilon$ produces a strictly negative value disagreeing with the positive
  Jacobian determinant.

## Source & Attribution

- **Title**: *Travelling waves in nonlinear magneto-inductive lattices*
- **Author(s)**: M. Agaoglou, M. Fečkan, M. Pospíšil, V. M. Rothos, H. Susanto
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2401.14108 (`arXiv:2401.14108v1`); DOI: https://doi.org/10.1016/j.jde.2015.09.043; *Journal of Differential Equations*, Volume 260, Issue 2, 2016, pp. 1717–1746.
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2401.14108v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axiomatic footprint**: All declarations in `Papers/arxiv_2401_14108.lean` and
  `Papers/arxiv_2401_14108/*.lean` are proved unconditionally under **standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and
  zero assumed open conjectures.
- **Coverage of compiled source (`P3.tex`, `arXiv:2401.14108v1`)**:
  - **Section 2**: Weighted $2\pi$-periodic Wiener spaces $X, Y, Z$, Banach algebra
    bound (Lemma 1), lattice dynamical system (1) and advance-delay travelling-wave ODE
    (2), nonlinear operator estimates (Lemma 2), non-resonant Banach contraction
    existence/uniqueness and Lipschitz dependence (Theorem 1), and explicit rational-phase spectral
    lower bounds $\Theta_1, \Theta_2, \Theta_3$ plus resonant-mode finiteness (Remark 1.1–1.3).
  - **Section 3**: Compact embeddings $Z \hookrightarrow Y \hookrightarrow X$,
    simple resonance `(R)`, Fredholm-type projection splitting $Z = R_1^Z \oplus R_2^Z$,
    real-analytic Lyapunov–Schmidt reduction $U_2(U_1, \varepsilon)$ and reduced planar cubic jet
    (36), cube-root resonant branch of order $O(|\varepsilon|^{1/3})$ (Theorem 2),
    scaled-forcing linear branch of order $O(|\varepsilon|)$ (Theorem 3), zero-resonant-mode
    $O(|\varepsilon|)$ and $\Theta(|\varepsilon|^{1/2})$ branches (Theorem 4 and first-order
    expansion (45)–(46) in Remark 2), 1-, 3-, and 5-branch multiplicity regimes and explicit
    Jacobian determinant polynomials (Remark 3.1), and simple vs. double resonance mode analysis
    including the double resonance $\{5, -5, 7, -7\}$ depicted in Figure 1 (Remark 3.2).
  - **Section 4**: Analytical asymptotic expansions, multiplicity thresholds,
    and rational enclosures for Examples 1–4.
  - **Section 5**: Consists solely of numerical continuation diagrams and
    numerical Floquet multiplier plots; it states no mathematical theorems, propositions, or
    lemmas.
- **Canonical carriers**: `PeriodicWiener m` (`m = 0, 1, 2` for $X, Y, Z$) is built directly on
  real-valued continuous $2\pi$-periodic functions via `AddCircle (2 * Real.pi)`, Fourier
  characters/coefficients (`fourier`, `fourierCoeff`, `AddCircle.periodicToContinuousMap`), and
  discrete $\ell^1(\mathbb{Z})$ convolution (`DiscreteConvolution.AddLpOneAlgebra ℤ`, `lp`), while
  differential and implicit-function arguments use Mathlib's `deriv`, `iteratedDeriv`, `ContDiff`,
  `ContDiffAt`, `IsCompactOperator`, and `ContractingWith`.
- **Statement discrepancies**: Minor typographical and boundary-condition discrepancies noted during
  formalization of `arXiv:2401.14108v1` are documented with standing-assumption witnesses in
  `## Formalization Notes` and `Papers/arxiv_2401_14108/DiscrepancyWitnesses.lean`.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2401_14108.lean` | Top-level umbrella re-exporting all modules of the formalization |
| `Papers/arxiv_2401_14108/Defs.lean` | Weighted $2\pi$-periodic Wiener spaces `PeriodicWiener m` ($X, Y, Z$), Fourier isometries, shifts, mode constructors, and Lemma 1 (`PeriodicWiener.lemma_one`) |
| `Papers/arxiv_2401_14108/Calculus.lean` | Bounded differentiation operators `deriv1CLM`, `deriv2CLM`, classical $C^1$/$C^2$ regularity, Leibniz rules, and real-analytic quadratic maps |
| `Papers/arxiv_2401_14108/Model.lean` | Lattice ODE (1) (`IsLatticeSolution`), travelling-wave ODE (2) (`IsTravellingWaveSolution`), operators $\mathcal{K}$ and $\mathcal{F}$, Lemma 2 (`lemma_two`), spectral infimum $\Theta$, and Theorem 1 (`theorem_one`, `theorem_one_lipschitz`) |
| `Papers/arxiv_2401_14108/NonResonance.lean` | Remark 1.1–1.3 (`remark_one_1`, `remark_one_2`, `remark_one_3`), parity comparison of $M_1$ vs. $M_2$, and resonant-mode bound `#resonantModes ≤ 2(p₂ + 1)` |
| `Papers/arxiv_2401_14108/ResonantDecomposition.lean` | Compact inclusions `PeriodicWiener.isCompactOperator_inclCLM`, simple resonance `IsSimpleResonance`, operators $\mathcal{K}, \mathcal{F}, \mathcal{G}, A$, and splitting $R_1^\kappa \oplus R_2^\kappa$ |
| `Papers/arxiv_2401_14108/LyapunovSchmidt.lean` | Real-analytic Lyapunov–Schmidt map `lyapunovSchmidtU2`, reduced planar map `bifurcationMap`, jet `bifurcationJet`, and sharp remainder bound `exists_bifurcationMap_sub_jet_bound` |
| `Papers/arxiv_2401_14108/PlanarCubic.lean` | Blow-up implicit function theorem, cube-root isotropic solver `cubicRootThm2`, linear solvers `linearRootThm3` and `solvePlanarLinear`, planar linear-plus-cubic root classification, and Jacobian determinant identities (54)–(55) |
| `Papers/arxiv_2401_14108/ResonanceBranches.lean` | Real-analytic blow-up branch theorem `exists_analytic_branch_of_rescaled_jet` and Theorem 2 (`theorem_two`, `theorem_two_smooth_branch`) |
| `Papers/arxiv_2401_14108/ScaledResonance.lean` | Scaled-forcing Lyapunov–Schmidt reduction and Theorem 3 (`theorem_three`) |
| `Papers/arxiv_2401_14108/TheoremFourLinear.lean` | Theorem 4 discriminant and linear-system parameters, first-order asymptotic expansion `theorem_four_first_order_expansion` (Remark 2, Equations (45)–(46)), and $O(|\varepsilon|)$ branch `theorem_four_order_eps` |
| `Papers/arxiv_2401_14108/SimpleResonance.lean` | Full Theorem 4 (`theorem_four`) and Remark 3.1 multiplicity theorems (`remark_two_1_con2`, `remark_two_1_con3`) |
| `Papers/arxiv_2401_14108/SpectralExamples.lean` | Remark 3.2 (`resCosSetTwo_four_eq`, `remark_two_2_simple`, `remark_two_2_double`) and Example 1 (`example_one`, `example_one_par1`) |
| `Papers/arxiv_2401_14108/ResonantExamples.lean` | Examples 2, 3, and 4 (`example_two`, `example_two_smooth_branch`, `example_three`, `example_four_smallest_branch`, `example_four_con2`, `example_four_con3`) |
| `Papers/arxiv_2401_14108/DiscrepancyWitnesses.lean` | Standing-assumption witnesses on `PeriodicWiener` carriers accompanying `## Formalization Notes` |

## Paper-to-Lean Correspondence

| Paper Item (`P3.tex`, `arXiv:2401.14108v1`) | Lean Declaration(s) (`namespace Papers.arxiv_2401_14108`) |
|:--- |:--- |
| Spaces $X, Y, Z$ & Lemma 1 | `PeriodicWiener`, `PeriodicWiener.lemma_one`, `PeriodicWiener.instNormedCommRingZero` |
| Equations (1), (2) | `IsLatticeSolution`, `IsTravellingWaveODE`, `IsTravellingWaveSolution`, `isTravellingWaveODE_iff_isLatticeSolution` |
| Lemma 2 (Equations (3)–(5)) | `lemma_two`, `lemma_two_eq3`, `lemma_two_eq4`, `lemma_two_eq5` |
| Spectral bound (7)–(8) & Theorem 1 (Equations (9)–(11)) | `theta`, `linOpInv`, `opNorm_linOpInv_le`, `rhoBound`, `theorem_one`, `theorem_one_lipschitz` |
| Remark 1.1–1.3 (Equations (13)–(16)) | `remark_one_1`, `resCosSetOne_eq_two_of_odd`, `resCosSetOne_eq_even_ssubset_two`, `remark_one_2`, `resonantModes_card_le`, `remark_one_3` |
| Compact embeddings & Simple resonance `(R)` | `PeriodicWiener.isCompactOperator_inclCLM`, `IsSimpleResonance`, `resLinEquiv` |
| Lyapunov–Schmidt reduction & jet (Equations (21)–(36)) | `lyapunovSchmidtU2`, `lyapunovSchmidtTotal`, `bifurcationMap`, `bifurcationJet`, `exists_bifurcationMap_sub_jet_bound` |
| Theorem 2 | `theorem_two`, `theorem_two_smooth_branch` |
| Theorem 3 | `theorem_three` |
| Theorem 4 & Remark 2 $O(\varepsilon)$ expansion (Equations (43)–(46)) | `theorem_four`, `theorem_four_order_eps`, `theorem_four_first_order_expansion` |
| Remark 3.1 (Equations (47)–(55)) | `remark_two_1_con2`, `remark_two_1_con3`, `planarCubicJacDet_slope_eq`, `planarCubicJacDet_mu0_plus_eq`, `planarCubicJacDet_mu0_minus_eq` |
| Remark 3.2 & Fig. 1 (Equation (56)) | `resCosSetTwo_four_eq`, `remark_two_2_simple`, `remark_two_2_double` |
| Example 1 (Equations (57)–(59)) | `example_one`, `example_one_par1` |
| Example 2 (Equations (60)–(61)) | `example_two`, `example_two_smooth_branch`, `example_two_fourier_and_cubic_root` |
| Example 3 (Equations (62)–(64)) | `example_three`, `example_three_linear_root_and_pairMode` |
| Example 4 (Equations (65)–(71)) | `example_four_smallest_branch`, `example_four_saddle_jacDet`, `example_four_con2`, `example_four_con3`, `example_four_literal_con3_iff_mu0_2` |
