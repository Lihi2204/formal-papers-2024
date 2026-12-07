# Simultaneous and Multiplicative Diophantine Approximation on Missing-Digit Fractals

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sam Chow and Han Yu, *Simultaneous and multiplicative Diophantine
approximation on missing-digit fractals* (`arXiv:2412.12070v2`), under namespace
`Papers.arxiv_2412_12070` (`Papers/arxiv_2412_12070/*.lean`).

## Scope

Every original theorem, lemma, corollary, definition, example, and open conjecture of the paper
(dated 2025-08-06 on arXiv), together with every cited external result invoked in the proofs —
namely the inhomogeneous Jarník–Besicovitch theorem of Levesley (Theorem 1.14), the Lebesgue
second-moment estimate of Chow–Yu (Theorem 2.8), and the Fourier $\ell^1$ dimension estimates of
Yu (Theorem A.1) — is formalized and proved completely under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` axioms.
The six purely contextual background/survey theorems stated in §1.1–1.3 and never invoked in the
paper's proofs (Theorem 1.1 Khinchin, Theorem 1.2 Gallagher, Theorem 1.4 Beresnevich–Yang/Datta,
Theorem 1.5 Chow–Yu hypersurfaces, Theorem 1.9 Khalil–Luethi, Theorem 1.10 Bénard–He–Zhang) and
the cited remark identity $\dim_{\ell^2}(\mu) = \dim_{\mathrm{H}}(\mathrm{supp}(\mu))$ (§2.2) are
omitted as background context.

Three source-text discrepancies in `GallagherOnFractals.tex`
(the omitted $[0, 1]^k$ support hypothesis in Theorem 1.8, the quantifier order of $\varepsilon > 0$
for Eq. (5.2) in Theorem 1.15, and the restriction of Eq. (2.2) to uniform Cantor–Lebesgue measures)
are proved via formal counterexamples/sharpness witnesses and sharply repaired; see
[Formalization Notes](#formalization-notes).

## Shared Reusable Foundations

Paper-independent missing-digit fractal/measure definitions and open-conjecture predicates are
placed in reusable `PaperLib` modules:

- `PaperLib/NumberTheory/DiophantineApproximation/MissingDigitFractals.lean`:
  missing-digit fractals $\mathcal{K}_{b, \mathcal{D}}$, missing-digit measures, Cantor–Lebesgue
  measures $\mu_{b, \mathcal{D}}$, simultaneous and multiplicative (homogeneous and inhomogeneous)
  approximation sets $W_k(\psi, \mathbf{y})$ and $W_k^\times(\psi, \mathbf{y})$, Khinchin and
  Gallagher measure predicates (Definition 1.11), and intrinsic approximation sets.
- `PaperLib/NumberTheory/DiophantineApproximation/MissingDigitConjectures.lean`:
  formal `Prop` definitions of multidimensional Littlewood's conjecture (Conjecture 1.3), the Dream
  Theorem conjecture for missing-digit fractals (Conjecture 1.6), and the Broderick–Fishman–Reich
  intrinsic VWA conjecture (Conjecture 1.21), together with equivalence lemmas and sharpness examples.

## Module Map (`Papers/arxiv_2412_12070/`)

| Module | Sections / Results Covered |
| :--- | :--- |
| `Defs.lean` | §1.8, §2.1–2.2: additive character `stdAddChar`, unit-cube Lebesgue measure, middle-third Cantor set/measure (Example 2.1), Hausdorff–Cantelli lemma (Lemma 2.2), Ahlfors regularity, Eq. (2.1), and Eq. (2.2) repair & counterexample |
| `FourierDim.lean` | §2.2: Fourier $\ell^t$ dimensions $\dim_{\ell^t}(\mu)$, $\dim_{\ell^1}(\mu)$, Cauchy–Schwarz comparison, and zero mass on coordinate/affine hyperplanes |
| `FourierDimension.lean` | Appendix A (§A.1–A.2): digit-block Fourier product formula, grid supremum bounds, and box/large-alphabet $\ell^1$ lower bounds |
| `AppendixBridge.lean` | Appendix A: Theorem A.1, Theorem A.2, split-measure $\dim_{\ell^1}$ additivity, and proper missing-digit non-vacuity witnesses for Eqs. (1.3), (1.1), and (1.2) |
| `MomentTransference.lean` | §2.3: first/second moments $E_N, M_N, V_N$, ETP/VTP predicates, Lemma 2.3, and Lemma 2.4 |
| `BumpSetup.lean` | §2.4: smooth compactly supported annulus bumps, $k$-dimensional Poisson summation, rapid Fourier decay, and divisor bounds |
| `ExpectationTransference.lean` | §3: Theorem 3.1 (Dyadic split ETP), Theorem 3.2 (Dyadic general ETP), and summable-error ETP criteria |
| `VarianceCounting.lean` | §4: Fourier variance identity, off-dual-box decay, and Diophantine counting estimates for partial-rank and full-rank frequency tuples |
| `VarianceTransference.lean` | §4: admissible function systems, Lemma 4.2 (normalized Fourier coefficient decay), and quantitative dyadic variance difference estimate |
| `VarianceTransferenceConclusion.lean` | §4: per-box dyadic ETP ratio bound and Theorem 4.1 (Variance Transference Principle) directly under Eq. (1.1) |
| `OverlapLemmas.lean` | §2.5: geometric and arithmetic overlap estimates for shifted rational annuli and dyadic boxes |
| `LebesgueSecondMoment.lean` | §2.5: Theorem 2.8 (Chow–Yu Lebesgue second-moment estimate for general admissible systems) |
| `PowerLawFullMeasure.lean` | §2.4–2.5: Examples 2.5–2.6 & Remark 2.7 (`exists_antitone_le_khinchin`, `exists_antitone_le_gallagher`), simultaneous/multiplicative Lebesgue QIA corollaries, and full Lebesgue measure for power-law inhomogeneous approximation |
| `ConvergentTheory.lean` | §5.1: Theorem 1.12 (inhomogeneous convergent Khinchin and split inhomogeneous convergent Gallagher) |
| `HausdorffBound.lean` | §1.2 & §5.3: support counterexamples to Theorem 1.8 (`shiftedCubeLebesgue`), quantitative Hausdorff upper bound for Theorem 1.15, and sharpness of Eq. (5.2) |
| `InhomJarnikBesicovitch.lean` | §1.5: Mass Transference Principle and Theorem 1.14 (Levesley's inhomogeneous Jarník–Besicovitch theorem) |
| `RationalCounting.lean` | §1.6 & §5.4: Theorem 1.17 and Corollary 1.18 ($\ell^\infty$ metric) |
| `IntrinsicApprox.lean` | §1.6–1.7 & §5.4–5.6: Euclidean $\ell^2$ variants of Theorem 1.17 and Corollary 1.18, Example 1.19, Theorem 1.20, and Theorem 1.22 |
| `DivergentTheory.lean` | §5.2: shared admissible-system ETP/VTP divergence bridge and inhomogeneous divergent Khinchin half of Theorem 1.13 |
| `MainTheorem.lean` | §1.2, §1.4–1.5, §5.2: inhomogeneous divergent Gallagher half of Theorem 1.13, Theorem 1.8, literal Theorem 1.15, and joint non-vacuity witnesses on proper missing-digit measures |

## Key Theorem Mapping

- **Theorem 1.8 (repaired with $[0, 1]^k$ support)**:
  `Papers.arxiv_2412_12070.main_theorem`,
  `Papers.arxiv_2412_12070.isKhinchinMeasure_of_mainAssumption`,
  `Papers.arxiv_2412_12070.isGallagherMeasure_of_mainAndSplit`
  (joint non-vacuity witnesses: `exists_properMissingDigit_isKhinchinMeasure`,
  `exists_properSplitMissingDigit_isKhinchin_and_isGallagher`).
- **Theorem 1.12**:
  `Papers.arxiv_2412_12070.isInhomConvergentKhinchin_of_weakAssumption`,
  `Papers.arxiv_2412_12070.isInhomConvergentGallagher_of_splitAssumption`.
- **Theorem 1.13**:
  `Papers.arxiv_2412_12070.isInhomDivergentKhinchin_of_mainAssumption`,
  `Papers.arxiv_2412_12070.isInhomDivergentGallagher_of_mainAssumption`,
  `Papers.arxiv_2412_12070.isInhomDivergent_of_mainAssumption`.
- **Theorem 1.14**:
  `Papers.arxiv_2412_12070.dimH_inhomSimulApproxSet_rpow`.
- **Theorem 1.15 (repaired quantifier order)**:
  `Papers.arxiv_2412_12070.dimH_inhomSimulApproxSet_inter_missingDigitFractal_le`,
  `Papers.arxiv_2412_12070.exists_eps_dimH_inhomSimulApproxSet_inter_missingDigitFractal_le`,
  `Papers.arxiv_2412_12070.hausdorffConvThm_exists_eps`.
- **Theorem 1.17 & Corollary 1.18**:
  `Papers.arxiv_2412_12070.rational_counting_missingDigit`,
  `Papers.arxiv_2412_12070.rational_counting_missingDigit_euclid`,
  `Papers.arxiv_2412_12070.counting_rational_points_on_fractal`,
  `Papers.arxiv_2412_12070.counting_rational_points_on_fractal_euclid`.
- **Example 1.19 & Theorem 1.20**:
  `Papers.arxiv_2412_12070.example_sharp_counting_lower`,
  `Papers.arxiv_2412_12070.example_sharp_counting_exists_small_dimH`,
  `Papers.arxiv_2412_12070.exists_missingDigitFractal_near_optimal_counting`.
- **Theorem 1.22**:
  `Papers.arxiv_2412_12070.intrinsic_approx_measure_zero`.
- **Lemmas 2.2–2.4 & Theorem 2.8**:
  `Papers.arxiv_2412_12070.hausdorffMeasure_limsup_eq_zero_of_hypercube`,
  `Papers.arxiv_2412_12070.measure_limsup_eq_zero_of_ETP`,
  `Papers.arxiv_2412_12070.le_measure_limsup_of_ETP_VTP`,
  `Papers.arxiv_2412_12070.lebesgue_secondMoment_admissible`.
- **Theorems 3.1–3.2 (ETP) & Theorem 4.1 / Lemma 4.2 (VTP)**:
  `Papers.arxiv_2412_12070.dyadic_split_ETP`,
  `Papers.arxiv_2412_12070.dyadic_general_ETP`,
  `Papers.arxiv_2412_12070.variance_transference_principle`,
  `Papers.arxiv_2412_12070.variance_transference_principle_exists_tau`.
- **Appendix A (Theorems A.1–A.2)**:
  `Papers.arxiv_2412_12070.fourierL1Dim_cantorLebesgueMeasure_of_card_ge`,
  `Papers.arxiv_2412_12070.liminf_inf_fourierL1Dim_cantorLebesgueMeasure`,
  `Papers.arxiv_2412_12070.fourierL1Dim_cantorLebesgueMeasure_box_ge`,
  `Papers.arxiv_2412_12070.digitBlockL1LowerBound_le_fourierL1Dim`.

## Source & Attribution

- **Title**: *Simultaneous and multiplicative Diophantine approximation on missing-digit fractals*
- **Author(s)**: Sam Chow, Han Yu
- **Copyright**: Copyright © 2025 Sam Chow, Han Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.12070 (`arXiv:2412.12070v2`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This section records factual discrepancies identified between the compiled LaTeX source
(`GallagherOnFractals.tex`, `arXiv:2412.12070v2`) and the formalized
statements in `Papers/arxiv_2412_12070/`. Each item is accompanied by a verified counterexample or
sharpness theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
and the corresponding sharp repair used in the formalization.

### 1. Theorem 1.8 (`GallagherOnFractals.tex:588–606`): omitted $[0, 1]^k$ support hypothesis

- **Compiled statement**: Theorem 1.8 states that if $\mu$ is a Borel probability measure on
  $\mathbb{R}^k$ satisfying $\dim_{\ell^1}(\mu) > k - \frac{k - 1}{k + 1}$, then $\mu$ is Khinchin
  (and if moreover $\mu = \mu_1 \times \cdots \times \mu_k$ is split with
  $\dim_{\ell^1}(\mu_j) > 1 - \frac{1}{k + 1}$, then $\mu$ is Gallagher).
- **Discrepancy**: The approximation sets $W_k(\psi)$ and $W_k^\times(\psi)$ are defined as
  subsets of $[0, 1)^k$ (`GallagherOnFractals.tex:497–505`), and the proofs via Theorems 1.12 and
  1.13 (`GallagherOnFractals.tex:673–693`) explicitly assume that $\mu$ is supported on $[0, 1]^k$.
  Without support in $[0, 1]^k$, a translated probability measure has the same Fourier transform
  modulus $|\hat{\mu}(\boldsymbol{\xi})|$ (hence the same $\ell^1$ Fourier dimension) while
  assigning zero measure to $[0, 1)^k$.
- **Formal counterexample**: In `Papers/arxiv_2412_12070/HausdorffBound.lean`, the shifted unit-cube
  Lebesgue measure `Papers.arxiv_2412_12070.shiftedCubeLebesgue k` on $[2, 3]^k$ is a split
  Borel probability measure (`isSplitMeasure_shiftedCubeLebesgue`) with
  $|\widehat{\mu}(\boldsymbol{\xi})| = |\widehat{\lambda_{[0, 1]^k}}(\boldsymbol{\xi})|$
  (`norm_integral_stdAddChar_shiftedCubeLebesgue`), hence full-$\mathbb{R}^k$ $\ell^1$ Fourier
  dimension $k$ (`exists_fullFourierL1Bound_shiftedCubeLebesgue`), yet fails both
  the Khinchin and Gallagher zero–one laws
  (`Papers.arxiv_2412_12070.not_isKhinchinMeasure_shiftedCubeLebesgue`,
  `Papers.arxiv_2412_12070.not_isGallagherMeasure_shiftedCubeLebesgue`).
- **Repair**: Adding the $[0, 1]^k$ support hypothesis $\mu(([0, 1]^k)^c) = 0$ matching
  Theorems 1.12–1.13 yields `Papers.arxiv_2412_12070.isKhinchinMeasure_of_mainAssumption`,
  `Papers.arxiv_2412_12070.isGallagherMeasure_of_mainAndSplit`, and
  `Papers.arxiv_2412_12070.main_theorem` in `Papers/arxiv_2412_12070/MainTheorem.lean`.

### 2. Theorem 1.15 (`GallagherOnFractals.tex:717–730`): quantifier order for $\varepsilon > 0$

- **Compiled statement**: Theorem 1.15 introduces $\varepsilon > 0$ depending only on $k$ and
  $\mathbf{y}$ ("Then there exists $\varepsilon > 0$ such that the following holds whenever
  $t < 1/k + \varepsilon$. Let $\mathcal{K}$ be a missing-digit fractal in $[0, 1]^k$ whose
  Cantor–Lebesgue measure $\mu$ satisfies Eq. (1.3)...").
- **Discrepancy**: In the proof (§5.3, `GallagherOnFractals.tex:1824–1835`,
  Eq. (5.2)), the comparison
  $n^k (n^{-(t + 1)})^\kappa \ll n (n^{-t})^k$ with $\kappa = \dim_{\ell^1}(\mu)$ requires
  $(t + 1)(k - \kappa) < 1$, i.e., $t < \frac{1}{k - \kappa} - 1$. As
  $\kappa \downarrow k - \frac{k}{k + 1}$, the threshold $\frac{1}{k - \kappa} - 1$ tends to
  $\frac{1}{k}$, so no single $\varepsilon > 0$ satisfies Eq. (5.2) uniformly across all
  missing-digit fractals satisfying Eq. (1.3).
- **Formal sharpness witness**: In `Papers/arxiv_2412_12070/HausdorffBound.lean`,
  `Papers.arxiv_2412_12070.not_firstTermDominates_of_gt` proves that Eq. (5.2)
  fails for every $t > \frac{1}{k - \kappa} - 1$, and
  `Papers.arxiv_2412_12070.exists_missingDigitFractal_not_firstTermDominates` constructs, for
  every $k \ge 1$ and every $\varepsilon > 0$, a proper missing-digit fractal $\mathcal{K}_{b, \mathcal{D}}$
  whose Cantor–Lebesgue measure satisfies Eq. (1.3) while Eq. (5.2)
  fails for $t = \frac{1}{k} + \frac{\varepsilon}{2} < \frac{1}{k} + \varepsilon$.
- **Repair**: Placing $\exists \varepsilon > 0$ after fixing the missing-digit fractal
  $\mathcal{K}_{b, \mathcal{D}}$ matches the proof's §5.3 threshold and gives the sharp
  quantitative bound for all
  $0 \le t < \frac{1}{k - \dim_{\ell^1}(\mu_{b, \mathcal{D}})} - 1$
  (`Papers.arxiv_2412_12070.dimH_inhomSimulApproxSet_inter_missingDigitFractal_le`,
  `Papers.arxiv_2412_12070.exists_eps_dimH_inhomSimulApproxSet_inter_missingDigitFractal_le`, and
  `Papers.arxiv_2412_12070.hausdorffConvThm_exists_eps`).

### 3. Section 2.2 (Eq. (2.2), `GallagherOnFractals.tex:1008–1013`): non-uniform missing-digit measures

- **Compiled statement**: Equation (2.2) states that if $\mu$ is a missing-digit
  measure and $\dim_{\mathrm{H}}(\mathrm{supp}(\mu)) = s$, then $\mu(B_r(\mathbf{y})) \ll r^s$
  for all $\mathbf{y} \in \mathbb{R}^k$ and $0 < r \le 1$.
- **Discrepancy**: This upper Ahlfors bound holds for every uniform Cantor–Lebesgue measure
  $\mu_{b, \mathcal{D}}$, but fails in general for non-uniform missing-digit measures because a
  digit $\mathbf{d}$ with probability $\mathbb{P}(\mathbf{d}) > |\mathcal{D}|^{-1}$ concentrates
  more mass on its cylinder than $b^{-s} = |\mathcal{D}|^{-1}$.
- **Formal counterexample**: In `Papers/arxiv_2412_12070/Defs.lean`,
  `Papers.arxiv_2412_12070.not_missingDigitMeasure_ball_le_dimH_support` proves that for $k = 1$,
  $b = 3$, and the missing-digit measure with weights $\mathbb{P}(0) = 3/4$ and $\mathbb{P}(2) = 1/4$
  (whose support is the middle-third Cantor set of Hausdorff dimension $\log 2 / \log 3$), no
  constant $C > 0$ satisfies $\mu(B_r(0)) \le C r^{\log 2 / \log 3}$ for all $0 < r \le 1$.
- **Repair**: For every uniform Cantor–Lebesgue measure $\mu_{b, \mathcal{D}}$, the exact Ahlfors
  $s$-regularity upper and lower bounds are proved in
  `Papers.arxiv_2412_12070.cantorLebesgueMeasure_ball_le`,
  `Papers.arxiv_2412_12070.le_cantorLebesgueMeasure_ball`, and
  `Papers.arxiv_2412_12070.isAhlforsRegularUpTo_cantorLebesgueMeasure`. For arbitrary
  missing-digit measures, the sharp general bound replaces $s$ by
  $-\log(\max_{\mathbf{d}} \mathbb{P}(\mathbf{d})) / \log b$
  (`Papers.arxiv_2412_12070.missingDigitMeasure_closedBall_le_maxProb`).
