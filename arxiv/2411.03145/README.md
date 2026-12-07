# Formalization of *Absolutely Continuous Representing Measures of Moment Sequences with an Emphasis on the Regularity of the Densities* (`arXiv:2411.03145v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of all compiled mathematical definitions, examples, lemmas, propositions, theorems, and corollaries in Sections 2–4 of Philipp J. di Dio, *"Absolutely Continuous Representing Measures of Moment Sequences with an Emphasis on the Regularity of the Densities"* (`arXiv:2411.03145v2`, Section 5 being a narrative summary of Sections 2–4), together with reusable moment-problem foundations in `PaperLib`.

Every compiled claim in Sections 2–4 holds on canonical carriers either verbatim or with sharp missing hypotheses / corrected formulas documented, witnessed by formal counterexamples, and proved in `## Formalization Notes` below.

## Source & Attribution

- **Title**: *Absolutely Continuous Representing Measures of Moment Sequences with an Emphasis on the Regularity of the Densities*
- **Author(s)**: Philipp J. di Dio
- **Copyright**: Copyright © 2024 Philipp J. di Dio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.03145 (`arXiv:2411.03145v2`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

- **Umbrella**: `Papers.arxiv_2411_03145` (`Papers/arxiv_2411_03145.lean`) — public re-export of all 16 paper leaves.

### Supporting `PaperLib` Modules

- `PaperLib.MeasureTheory.Measure.RichterMoment` — Richter's discrete representing theorem for finite-dimensional measurable function spaces (`MeasureTheory.exists_pos_sum_eval_of_representsSubspaceMoments`, `MeasureTheory.exists_weightedDiracSum_of_representsSubspaceMoments`).
- `PaperLib.MeasureTheory.Measure.BernsteinMoment` — univariate and multivariate Bernstein basis polynomials, Bernstein $L^1$ bounds, and positive/signed Hausdorff moment bounds.
- `PaperLib.MeasureTheory.Measure.SignedHausdorff` — univariate and multivariate signed Hausdorff moment characterizations via `RadonSignedMeasure`.

### Paper Modules (`Papers.arxiv_2411_03145.*`)

| Module | Source section (`main.tex`) | Mathematical scope & key theorems |
| :--- | :--- | :--- |
| `Defs` | Sec. 2 (Definition 2.1, Eq. (1)); Secs. 3–4 (moment derivatives) | `IsDiracApproxFamily`, `HasL1DensityFamily`, `HasSmoothDensityFamily`, `HasCompactSmoothDensityFamily`, `truncatedMomentCone`, `momentDeriv`, `mvMomentDeriv`, `mvComplexMomentDeriv`. |
| `CharSeriesDefs` | Sec. 4 (full-space characteristic series) | `mvCharSeries`, `mvCharSeriesReal`, `IsEntireMvCharSeries`, `mvCharSeriesOdd`, `mvCharSeriesEven`, `RepresentsMvMoments`, `IsDeterminateMvMomentSeq`. |
| `TruncatedMoments` | Sec. 2.1–2.3, 2.5 (Example 2.2, Richter's Theorem 2.4, Theorem 2.5, Corollary 2.7) | Gaussian & mollifier Dirac-approximating families, `richter_truncated_moment`, `exists_diracApprox_sum_of_mem_interior`, `boolSign_zero_mem_interior_and_no_pos_atom`, `exists_pos_diracApprox_sum_of_mem_interior_of_ne_zero`, `exists_{l1,smooth,compactSmooth}_density_of_mem_interior`. |
| `TruncatedDiscontinuous` | Sec. 2.1, 2.4 (Example 2.3) | Discontinuous test-space obstruction (`not_exists_l1_density_discontInteriorFunctional`) and augmented-measure smooth resolution (`exists_smooth_density_discontAugmentedMeasure`). |
| `TruncatedMomentFaces` | Sec. 2.1, 2.6 (Corollary 2.6, Corollary 2.8) | `ambrozie_zero_density_counterexample`, repaired `ambrozie_interior_iff_exists_l1_density`, and boundary-face density extensions (`exists_{l1,smooth,compactSmooth}_density_on_proper_face_of_mem_frontier`). |
| `CompactUnitCube` | Sec. 3 (Signed Hausdorff's Theorem 3.1, Theorem 3.2, Examples 3.3–3.4) | `signedHausdorff_unitInterval_iff`, `absCont_piecewiseContinuous_counterexample`, sharp `absCont_unitInterval_iff` & `absCont_unitInterval_nonneg`, `counter1_integrableOn_and_not_deriv_integrableOn`, `counter2_compiled_deriv_typo_counterexample`, `counter2_continuousOn_and_not_deriv_integrableOn`. |
| `CompactUnitCubeMultiv` | Sec. 3 (Corollary 3.5) | `mixedFirstPartials`, `HasUnitCubeMixedDistDeriv`, `unitCubeCDF`, `absCont_unitCube_iff`, `absCont_unitCube_nonneg`. |
| `CompactSmoothRegularity` | Sec. 3 (Eq. (5), Corollary 3.6) | `HasGlobalDistDerivOrder`, `unitIntervalIterAntideriv`, `crAbsCont_right_endpoint_counterexample`, `crAbsCont_unitInterval_iff`, `crAbsCont_unitInterval_nonneg`. |
| `CompactCenteredCubeDefs` | Sec. 3 (Theorem 3.7 setup) | `CenteredCube`, `centeredBernsteinL1Sum`, `signedReflectSeq`, `HasCenteredMixedRegularity`, `HasCenteredGlobalMixedDistDeriv`, `crAbsContGeneral_unique`, `crAbsContGeneral_nonneg`. |
| `CompactCenteredCube` | Sec. 3 (Theorem 3.7, Eq. (6)) | `crAbsContGeneral_iff` and boundary-vanishing counterexample `crAbsContGeneral_const_one_counterexample`. |
| `FourierMoments` | Sec. 4 (Eqs. (7)–(8)) | `fourierMomentDensity`, `fourierMomentDensityReal`, `𝓕`/`𝓕⁻`/`bochnerFourier` rescaling, `integral_monomial_mul_eq_of_fourier_eq_mvCharSeriesReal`, `charFun_eq_mvCharSeriesReal_of_representsMvMoments`. |
| `FourierDensityL1` | Sec. 4 (Theorem 4.1) | `fourierDensity_bounded_continuous`, `fourierDensity_signed_moment_counterexample`, sharp `fourierDensity_signed_represents`, unconditional `fourierDensity_determinate_of_nonneg`. |
| `FourierSmoothDensity` | Sec. 4 (Corollary 4.4, Remark 4.5, Eq. (9)) | `density_of_contDiff_compact`, `exists_nonzero_density_of_contDiff_compact`, `truncMvCharFinset`, `truncMvCharSimplexFinset`, `tendsto_iterated_truncated_fourierMomentDensity`, `tendsto_iterated_truncated_fourierMomentDensity_totalDeg`, and `gapprox_prefactor_counterexample`. |
| `FourierExamples` | Sec. 4 (Examples 4.2, 4.3, 4.6, 4.7) | `altEvenOneSeq_charSeries_counterexample` & `gaussianVarTwoSeq_density_determinate`; `altFourOneSeq_charSeries_counterexample` & `quarticDecaySeq_schwartz_signed_density`; `allOneSeq_dirac_determinate`; `unitIntervalMomentSeq_indicator_l2`. |
| `FourierDensityL2` | Sec. 4 (Theorem 4.8, Corollary 4.9) | `fourierDensityL2_signed_counterexample`, sharp `fourierDensityL2_complex_represents`, unconditional `fourierDensityL2_determinate_of_nonneg`, `densityL2Compact_tfae`. |
| `FourierSobolevBochner` | Sec. 4 (Corollary 4.10, Remark 4.11, Eqs. (10)–(11), Theorem 4.12) | `densityL2Compact_sobolev_tfae`, `densityL2Compact_sobolev_wkp_iff`, `distDeriv_measure_charSeries_and_compactSupport`, `levyInversion_of_isEntireMvCharSeries`, `integral_schwartz_neg_eq_inverseMeasure`, `inverseMeasure_sign_counterexample`, repaired `integral_schwartz_eq_inverseMeasure_neg_exp` / `_neg_arg`, `bochnerTest_hermitian`, `bochnerTest_tfae`. |

## Formalization Notes

All references below cite `main.tex` (`arXiv:2411.03145v2`). Every counterexample and sharp repair is verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Atom count $k \ge 0$ vs. $k \ge 1$ in Theorem 2.5 (`main.tex:352-364`)**
   - **Discrepancy**: Theorem 2.5 allows an arbitrary finite-dimensional subspace $\mathcal{V}$ of measurable functions without requiring $1 \in \mathcal{V}$, yet states $k \in \mathbb{N}$ ($1 \le k \le n$) positive coefficients $c_i > 0$. When $1 \notin \mathcal{V}$, the zero functional $L = 0$ can lie in the interior of the moment cone and forces $k = 0$ (matching $k \in \mathbb{N}_0$ in Richter's Theorem 2.4 at `main.tex:339`).
   - **Witness**: `Papers.arxiv_2411_03145.boolSign_zero_mem_interior_and_no_pos_atom` (`TruncatedMoments.lean`), using $\mathcal{V} = \mathrm{span}\{\mathrm{sgn}\}$ on `Bool` (`dim V = 1`), where `0 ∈ interior (truncatedMomentCone V)` admits no $k = 1$ representation with $c_0 > 0$.
   - **Repair**: Allowing $k \ge 0$ (`Papers.arxiv_2411_03145.exists_diracApprox_sum_of_mem_interior`) holds unconditionally, while $1 \le k \le n$ (`Papers.arxiv_2411_03145.exists_pos_diracApprox_sum_of_mem_interior_of_ne_zero`) holds whenever $L \neq 0$ (in particular whenever $1 \in \mathcal{V}$ and $L \neq 0$).

2. **Positivity condition in Ambrozie's Corollary (Corollary 2.6, `main.tex:378-391`)**
   - **Discrepancy**: Condition (ii) requires only $\rho \in L^1(\mathcal{X}, \lambda)$ with $\rho \ge 0$, omitting $\int_{\mathcal{X}} \rho\,\mathrm{d}\lambda > 0$ (equivalently $L \neq 0$). Taking $\rho = 0$ represents $L = 0$, which lies on the boundary of the moment cone rather than in its interior when $1 \in \mathcal{V}$.
   - **Witness**: `Papers.arxiv_2411_03145.ambrozie_zero_density_counterexample` (`TruncatedMomentFaces.lean`), with $\mathcal{X} = [-1, 1] \subseteq \mathbb{R}$, $I = \{0\}$, and $\rho \equiv 0$.
   - **Repair**: Adding $0 < \int_{\mathcal{X}} \rho\,\mathrm{d}\lambda_{\mathcal{X}}$ yields the sharp equivalence `Papers.arxiv_2411_03145.ambrozie_interior_iff_exists_l1_density`.

3. **Regularity of the representing density in Theorem 3.2 (`main.tex:536-579`)**
   - **Discrepancy**: Condition (i) requires the representing density $f : [0, 1] \to \mathbb{R}$ to be piecewise continuous, asserting at `main.tex:574` that $f(x) = \int_{-\infty}^x 1\,\mathrm{d}\mu$ is piecewise continuous for every $C([0,1], \mathbb{R})$-regular signed measure $\mu$. When $\mu$ has an infinite countable set of atoms dense in $[0, 1]$, its distribution function has a dense set of jump discontinuities and has no $L^1$ representative continuous outside any finite set.
   - **Witness**: `Papers.arxiv_2411_03145.absCont_piecewiseContinuous_counterexample` (`CompactUnitCube.lean`), built from $\mu = \sum_{m=0}^\infty 2^{-(m+1)}(\delta_{q_m} - \delta_1)$ over an enumeration $(q_m)$ of $\mathbb{Q} \cap (0, 1)$.
   - **Repair**: Replacing piecewise continuity with boundedness and `volume`-a.e. continuity (matching right-continuous bounded-variation CDFs) yields the sharp equivalence `Papers.arxiv_2411_03145.absCont_unitInterval_iff` (and `Papers.arxiv_2411_03145.absCont_unitInterval_nonneg`).

4. **Derivative formula in Example 3.4 (`main.tex:596-600`)**
   - **Discrepancy**: For $f(x) = x \sin(x^{-2})$ on $(0, 1]$, `main.tex:598` prints $f'(x) = \sin(x^{-2}) - 2 x^{-2} \sin(x^{-2})$ instead of $\sin(x^{-2}) - 2 x^{-2} \cos(x^{-2})$.
   - **Witness**: `Papers.arxiv_2411_03145.counter2_compiled_deriv_typo_counterexample` (`CompactUnitCube.lean`) verifies at $x = 1/\sqrt{\pi} \in (0, 1)$ that the actual derivative is $2\pi \neq 0$, whereas the printed expression vanishes.
   - **Repair**: `Papers.arxiv_2411_03145.counter2_continuousOn_and_not_deriv_integrableOn` proves continuity of $f$ on $[0, 1]$, the exact derivative formula with $\cos(x^{-2})$, unbounded total variation, and non-integrability of $f'$ on $(0, 1)$.

5. **Right-endpoint vanishing in Corollary 3.6 (`main.tex:679-711`)**
   - **Discrepancy**: Condition (i) imposes vanishing of $f^{(j)}(x)$ only for $x \le 0$ and omits vanishing for $x \ge 1$. Taking the continuous ramp $f(x) = \max(0, \min(x, 1))$ satisfies $f(x) = 0$ for $x \le 0$ and has global 2nd distributional derivative $\delta_0 - \delta_1$ supported on $[0, 1]$, yet $s_i = \int_0^1 x^i f(x)\,\mathrm{d}x = (i + 2)^{-1}$ yields $(\partial^2 s)_{i+2} = i + 1$, whose Bernstein $L^1$ sums diverge.
   - **Witness**: `Papers.arxiv_2411_03145.crAbsCont_right_endpoint_counterexample` (`CompactSmoothRegularity.lean`).
   - **Repair**: Adding $f(x) = 0$ for all $x \ge 1$ yields the sharp equivalence `Papers.arxiv_2411_03145.crAbsCont_unitInterval_iff` (and `Papers.arxiv_2411_03145.crAbsCont_unitInterval_nonneg`).

6. **Boundary vanishing in Theorem 3.7 (`main.tex:728-765`)**
   - **Discrepancy**: Condition (i) omits boundary vanishing of $f$ (and its derivatives up to order $r$) on $\partial([-1/2, 1/2]^n)$, which is needed because global distributional differentiation on $\mathbb{R}^n$ of the extension by $0$ outside $[-1/2, 1/2]^n$ introduces boundary Dirac/normal-derivative terms when $f$ does not vanish at $\partial([-1/2, 1/2]^n)$. For $n = 1, r = 0$, $f \equiv 1$ is $C^\infty$ with zero interior 2nd derivative, yet admits no reflected centered-Bernstein decomposition.
   - **Witness**: `Papers.arxiv_2411_03145.crAbsContGeneral_const_one_counterexample` (`CompactCenteredCube.lean`).
   - **Repair**: Imposing vanishing outside $(-1/2, 1/2)^n$ on the global extension yields the sharp characterization `Papers.arxiv_2411_03145.crAbsContGeneral_iff`.

7. **Moment-integrability hypothesis in signed Theorem 4.1(i) (`main.tex:863-880`)**
   - **Discrepancy**: Part (i) states that if $f(z) = \sum_{\alpha} \frac{i^{|\alpha|} s_\alpha}{\alpha!} z^\alpha$ is entire and in $L^1(\mathbb{R}^n, \mathbb{C})$, then $s$ is represented by the signed measure $g(x)\,\mathrm{d}x$ with $g = (2\pi)^{-n} \check{f}$. However, $f \in L^1(\mathbb{R}, \mathbb{C})$ being entire does not ensure $x^\alpha g(x) \in L^1(\mathbb{R})$ (nor even $g \in L^1(\mathbb{R})$), and differentiation under the Fourier integral at $0$ fails without moment integrability.
   - **Witness**: `Papers.arxiv_2411_03145.fourierDensity_signed_moment_counterexample` (`FourierDensityL1.lean`), using `sincSqQuadSeq` ($s_{4k} = (-1)^k (4k)! / (2k+1)!$, $0$ otherwise), whose series sums to $\sin(z^2)/z^2 \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ while admitting no $L^1$ density $g$ with $x^2 g \in L^1(\mathbb{R})$ and Fourier transform $f$.
   - **Repair**: Assuming $x^\alpha g \in L^1(\mathbb{R}^n)$ for all $\alpha$ (which follows automatically when $g \ge 0$) yields `Papers.arxiv_2411_03145.fourierDensity_signed_represents`; Theorem 4.1(ii) (`g ≥ 0`) holds unconditionally (`Papers.arxiv_2411_03145.fourierDensity_determinate_of_nonneg`).

8. **Factorial factors in Examples 4.2 and 4.3 (`main.tex:893-924`)**
   - **Discrepancy**:
     - Example 4.2 (`main.tex:894-905`) takes $s = (1, 0, 1, 0, \dots)$ and writes $\sum_{k=0}^\infty \frac{i^{2k}}{(2k)!} z^{2k} = e^{-z^2}$; in fact this series equals $\cos z \notin L^1(\mathbb{R})$, whose unique representing measure is $\frac{1}{2}(\delta_1 + \delta_{-1})$ (`Papers.arxiv_2411_03145.altEvenOneSeq_charSeries_counterexample`).
     - Example 4.3 (`main.tex:911-922`) takes $s = (1, 0, 0, 0, -1, 0, 0, 0, 1, \dots)$ and writes $\sum_{k=0}^\infty \frac{i^{4k} (-1)^k}{(4k)!} z^{4k} = e^{-z^4}$; this series equals $\cos(z/\sqrt{2})\cosh(z/\sqrt{2}) \notin L^1(\mathbb{R})$ (`Papers.arxiv_2411_03145.altFourOneSeq_charSeries_counterexample`).
   - **Repair** (`FourierExamples.lean`):
     - Using $s_{2k} = (2k)!/k!$ yields $f(z) = e^{-z^2} \in L^1(\mathbb{R})$ and density $g(x) = (2\sqrt{\pi})^{-1} e^{-x^2/4}$ (`Papers.arxiv_2411_03145.gaussianVarTwoSeq_density_determinate`).
     - Using $s_{4k} = (-1)^k (4k)!/k!$ (so $s_4 = -24 < 0$) yields $f(z) = e^{-z^4} \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ and a Schwartz signed representing density (`Papers.arxiv_2411_03145.quarticDecaySeq_schwartz_signed_density`).

9. **Missing $(2\pi)^{-n}$ prefactor in Equation (9) of Remark 4.5 (`main.tex:945-955`)**
   - **Discrepancy**: Equation (9) (`main.tex:949`) writes $g(x) = \lim_{R\to\infty} \lim_{d\to\infty} \int_{[-R,R]^n} e^{-i\cdot\langle x,z\rangle} \sum_{\alpha\in\mathbb{N}_0^n : |\alpha|\le d} \frac{i^{|\alpha|} s_\alpha}{\alpha!} z^\alpha\,\mathrm{d}z$, omitting the $(2\pi)^{-n}$ inverse-Fourier prefactor present in Equation (8) (`main.tex:876`) and Corollary 4.4 (`main.tex:939`). Without $(2\pi)^{-n}$, the iterated limit evaluates to $(2\pi)^n g(x)$ rather than $g(x)$ whenever $g(x) \neq 0$.
   - **Witness**: `Papers.arxiv_2411_03145.gapprox_prefactor_counterexample` (`FourierSmoothDensity.lean`), using $n = 1$ and a smooth compactly supported nonnegative bump density $g \in C_c^\infty(\mathbb{R}, \mathbb{R})$ with $g(0) = 1$, where the unscaled iterated limit at $x = 0$ converges to $2\pi \neq 1 = g(0)$.
   - **Repair**: Restoring the $(2\pi)^{-n}$ prefactor yields both the total-degree $|\alpha| = \sum_j \alpha_j \le d$ truncation theorem `Papers.arxiv_2411_03145.tendsto_iterated_truncated_fourierMomentDensity_totalDeg` (over `Papers.arxiv_2411_03145.truncMvCharSimplexFinset`) and the hypercube-truncation theorem `Papers.arxiv_2411_03145.tendsto_iterated_truncated_fourierMomentDensity` (over `Papers.arxiv_2411_03145.truncMvCharFinset`).

10. **Moment-integrability hypothesis in signed Theorem 4.8(i) (`main.tex:1010-1030`)**
    - **Discrepancy**: As in Theorem 4.1(i), entireness of $f$ and $f \in L^2(\mathbb{R}^n, \mathbb{C})$ do not imply that $(2\pi)^{-n/2} \check{f}$ belongs to $L^1(\mathbb{R}^n)$ or has integrable polynomial moments.
    - **Witness**: `Papers.arxiv_2411_03145.fourierDensityL2_signed_counterexample` (`FourierDensityL2.lean`), again using `sincSqQuadSeq`, where $f \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ yet neither `fourierMomentDensityL2 hf` nor any complex $L^1$ density with $x^2 g \in L^1$ represents `sincSqQuadSeq`.
    - **Repair**: Requiring $x^\alpha g \in L^1(\mathbb{R}^n)$ for all $\alpha$ yields `Papers.arxiv_2411_03145.fourierDensityL2_complex_represents`; Theorem 4.8(ii) (`g ≥ 0` a.e.) holds unconditionally (`Papers.arxiv_2411_03145.fourierDensityL2_determinate_of_nonneg`).

11. **Fourier-inversion sign in Equation (11) of Remark 4.11 (`main.tex:1194-1196`)**
    - **Discrepancy**: With $\hat\mu(z) = \int_{\mathbb{R}^n} e^{i\langle u, z\rangle}\,\mathrm{d}\mu(u)$ (Eq. (7)) and the conventions $(\mathcal{F}\varphi)(x) = \int \varphi(z) e^{-i\langle x, z\rangle}\,\mathrm{d}z$, $(\mathcal{F}^{-1}\varphi)(x) = (2\pi)^{-n} \int \varphi(z) e^{i\langle x, z\rangle}\,\mathrm{d}z$ (`main.tex:1184-1186`), substituting $\mathcal{F}^{-1}$ into $\langle \mathcal{F}^{-1}\varphi, \hat\mu \rangle$ gives $e^{-i\langle x, z\rangle}$ or $\hat\mu(-z)$, because $\mathcal{F}\mu(z) = \hat\mu(-z)$ while $\int \varphi(x) e^{i\langle x, z\rangle}\,\mathrm{d}x = (2\pi)^n (\mathcal{F}^{-1}\varphi)(z)$. Literally pairing $\int \varphi(x) e^{i\langle x, z\rangle}\,\mathrm{d}x$ with $f(z) = \hat\mu(z)$ evaluates to $\int_{\mathbb{R}^n} \varphi(-x)\,\mathrm{d}\mu(x)$ (`Papers.arxiv_2411_03145.integral_schwartz_neg_eq_inverseMeasure`) rather than $\mu(\varphi)$.
    - **Witness**: `Papers.arxiv_2411_03145.inverseMeasure_sign_counterexample` (`FourierSobolevBochner.lean`), taking $n = 1$, $\mu = \delta_{e_0}$, $s = (1, 1, 1, \dots)$, and a smooth bump $\varphi$ supported near $e_0$, giving $\int \varphi\,\mathrm{d}\mu = 1 \neq 0 = \varphi(-e_0)$.
    - **Repair**: Changing $e^{i\langle x, z\rangle}$ to $e^{-i\langle x, z\rangle}$ (`Papers.arxiv_2411_03145.integral_schwartz_eq_inverseMeasure_neg_exp`) or evaluating $f(-z)$ (`Papers.arxiv_2411_03145.integral_schwartz_eq_inverseMeasure_neg_arg`) recovers $\int_{\mathbb{R}^n} \varphi(x)\,\mathrm{d}\mu(x)$.
