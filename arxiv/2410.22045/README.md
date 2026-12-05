# Hilbert Space of Complex-Valued Harmonic Functions in the Unit Disc

Lean 4 formalization of **arXiv:2410.22045v1**: *Hilbert Space of Complex-Valued Harmonic Functions in the Unit Disc* by Tseganesh Getachew Gebrehana and Hunduma Legesse Geleta.

## Formalization Notes

Three mathematical conventions and printed-formula adjustments encountered when formalizing `arXiv:2410.22045v1` are documented in detail in [Formalization Notes](#formalization-notes), each paired with compiling Lean counterexamples and amended theorems:

1. **Canonical normalization $b_0 = 0$ ($g(0) = 0$) and corollary proof exponent**: Following Duren (*Harmonic Mappings in the Plane*, 2004, Ch. 1), `MemHarmonicHardySpace` normalizes $b_0 = 0$ so that the analytic and anti-analytic Taylor coefficients $(a_n)$ and $(b_n)$ are uniquely determined by the function $f : \mathbb{D} \to \mathbb{C}$, making $\|\cdot\|_{H_h^2}$ positive-definite and eliminating the $n = m = 0$ cross-term in the radial Parseval identity $M_2^2(f, r) = \sum_{n=0}^\infty (|a_n|^2 + |b_n|^2) r^{2n}$. In Corollary 3.2, taking square roots yields the sharp contraction $\|f\|_{H_h^2} \le \|f\|_{H_h^\infty}$.
2. **Harmonic Littlewood–Paley identity**: Matching the radial-series derivation in Section 3, `HarmonicHardySpace.norm_sq_eq_littlewoodPaley` equates $\|f\|_{H_h^2}^2$ (with the square exponent) to $|f(0)|^2 + 2 \int_{\mathbb{D}} (|\partial_z f(z)|^2 + |\partial_{\bar z} f(z)|^2) \log(1 / |z|) \, dA(z)$, reducing to `‖deriv f.diskFunction z‖ ^ 2` when $f$ is holomorphic (`norm_sq_eq_littlewoodPaley_analytic`).
3. **Reproducing kernel constant term and norm**: Under $b_0 = 0$, the anti-analytic geometric series starts at $n = 1$, so the reproducing kernel in $H_h^2(\mathbb{D})$ is $K_\alpha(z) = \frac{1}{1 - \overline{\alpha} z} + \frac{1}{1 - \alpha \overline{z}} - 1$ (`reproducingKernel_apply`), with squared norm $\|K_\alpha\|_{H_h^2}^2 = \frac{1 + |\alpha|^2}{1 - |\alpha|^2}$ (`norm_reproducingKernel_sq`).

In addition, `HarmonicHardySpace.geometricHarmonicWitness` ($f(z) = \frac{1}{1 - z/2} + \frac{\overline{z}/3}{1 - \overline{z}/3}$, with $\|f\|_{H_h^2}^2 = \frac{35}{24}$) provides an explicit non-polynomial, genuinely non-holomorphic element inhabiting $H_h^2(\mathbb{D})$.

This document records statement discrepancies encountered while formalizing **arXiv:2410.22045v1** (*"Hilbert Space of Complex-Valued Harmonic Functions in the Unit Disc"* by Tseganesh Getachew Gebrehana and Hunduma Legesse Geleta, posted 2024-10-29). For each item, we cite the exact location in `arXiv:2410.22045v1` (`main.tex`), explain the mathematical issue respectfully, reference compiling Lean 4 counterexamples on genuine unit-disc harmonic functions, and reference the repaired Lean 4 theorems (all inside `namespace Papers.arxiv_2410_22045`).

---

### 1. Canonical Normalization $g(0) = 0$ ($b_0 = 0$) in the Series Norm, Radial Parseval Identity, and Corollary Proof Display

- **Source location (`arXiv:2410.22045v1`)**:
  - Section 2, Theorem 2.1 (`main.tex`, lines 106–115) and inner product display (`main.tex`, lines 140–143).
  - Section 3, Theorem 3.1 (`main.tex`, lines 158–187) and Corollary 3.2 proof (`main.tex`, line 212).
- **Note**:
  In planar harmonic function theory (e.g. Duren, *Harmonic Mappings in the Plane*, 2004, Ch. 1, cited as `[3]` in `main.tex`, line 93), the canonical representation $f(z) = h(z) + \overline{g(z)} = \sum_{n=0}^\infty a_n z^n + \sum_{n=1}^\infty \overline{b_n z^n}$ of a complex-valued harmonic function on the open unit disc $\mathbb{D}$ normalizes $g(0) = 0$ ($b_0 = 0$) so that $(a_n)_{n \ge 0}$ and $(b_n)_{n \ge 1}$ are uniquely determined by the function $f : \mathbb{D} \to \mathbb{C}$. In `arXiv:2410.22045v1`, both sums are written starting at $n = 0$ without explicitly stating $b_0 = 0$:
  1. **Well-definedness and positive-definiteness of $\|\cdot\|_{H_h^2}$ on functions**: If $b_0$ is unconstrained, the decomposition $f = (h + c) + \overline{(g - \overline{c})}$ leaves $(a_0, b_0)$ non-unique for a given function $f : \mathbb{D} \to \mathbb{C}$. Taking $a = (1, 0, 0, \dots)$ and $b = (-1, 0, 0, \dots)$ produces the identically zero harmonic function $f(z) = 1 + \overline{(-1)} = 0$ on $\mathbb{D}$ while $\sum_{n=0}^\infty (|a_n|^2 + |b_n|^2) = 2 \neq 0$.
  2. **Zero-frequency cross-term in the radial integral mean $M_2^2(f, r)$**: In the proof of Theorem 3.1 (`main.tex`, lines 171–186), integrating $|f(r e^{i\theta})|^2$ over $[-\pi, \pi]$ eliminates the cross-terms $2\Re(a_m b_n r^{m+n} e^{i(n+m)\theta})$ whenever $n + m \ge 1$, because $\int_{-\pi}^\pi e^{i k \theta} \, d\theta = 0$ for $k \neq 0$. When $n = m = 0$, however, $e^{i(0)\theta} = 1$ integrates to $2\pi$, leaving an extra $2\Re(a_0 b_0)$ term. Taking $a = (1, 0, 0, \dots)$ and $b = (1, 0, 0, \dots)$ gives the constant harmonic function $F(z) = 2$ with $M_2^2(F, r) = 4$ for every $r \in [0, 1)$, whereas $\sum_{n=0}^\infty (|a_n|^2 + |b_n|^2) r^{2n} = 2$.
  3. **Accompanying indexing and exponent notes**: Under $b_0 = 0$, the complex-linear isometric bijection $H_h^2(\mathbb{D}) \simeq \ell^2(\mathbb{N}, \mathbb{C})$ in Theorem 2.2 (`main.tex`, lines 150–151) maps even indices to $a_n$ and odd indices to $\overline{b_{n+1}}$ so that pointwise scalar multiplication $(\alpha \cdot f)(z) = \alpha h(z) + \overline{\overline{\alpha} g(z)}$ is complex-linear (`HarmonicHardySpace.equivLp`). In the proof of Corollary 3.2 (`main.tex`, line 212), the display writes $\lim_{r \to 1^-} M_2(f, r) \le \|f\|_{H_h^\infty}^2$ from $M_2^2(f, r) \le \|f\|_{H_h^\infty}^2$; for the constant function $f \equiv 1/2$, $\lim_{r \to 1^-} M_2(f, r) = \|f\|_{H_h^2} = 1/2 > 1/4 = \|f\|_{H_h^\infty}^2$. Taking square roots yields the sharp norm contraction $\lim_{r \to 1^-} M_2(f, r) = \|f\|_{H_h^2} \le \|f\|_{H_h^\infty}$ (`BoundedHarmonicSpace.norm_toHarmonicHardySpaceCLM_le`).
- **Lean counterexamples** (in `namespace Papers.arxiv_2410_22045`):
  - `exists_unnormalized_zero_harmonic_nonzero_coeff_sum` (`Papers/arxiv_2410_22045/Defs.lean`)
  - `exists_unnormalized_harmonicIntegralMeanSq_ne_tsum` (`Papers/arxiv_2410_22045/IntegralMeans.lean`)
  - `BoundedHarmonicSpace.exists_norm_gt_norm_sq` (`Papers/arxiv_2410_22045/BoundedHarmonic.lean`)
- **Repaired Lean declarations** (in `namespace Papers.arxiv_2410_22045`):
  - `MemHarmonicHardySpace`, `eq_of_hasSum_add_conj_unitDisc` (`Papers/arxiv_2410_22045/Defs.lean`)
  - `HarmonicHardySpace.isNorm_harmonicHardySpace`, `HarmonicHardySpace.equivLp` (`Papers/arxiv_2410_22045/HilbertSpace.lean`)
  - `hasSum_harmonicIntegralMeanSq_add_conj`, `HarmonicHardySpace.harmonicIntegralMeanSq_diskFunction_eq_tsum` (`Papers/arxiv_2410_22045/IntegralMeans.lean`)
  - `BoundedHarmonicSpace.norm_toHarmonicHardySpaceCLM_le` (`Papers/arxiv_2410_22045/BoundedHarmonic.lean`)

---

### 2. Squared Norm and Wirtinger Derivative Density in the Harmonic Littlewood–Paley Identity

- **Source location (`arXiv:2410.22045v1`)**:
  - Section 3, Theorem 3.3 and proof (`main.tex`, lines 218–248).
- **Note**:
  Theorem 3.3 is printed (`main.tex`, lines 220, 244, 247) as
  $$\|f\|_{H_h^2} = |f(0)|^2 + 2 \int_{\mathbb{D}} |f'(z)|^2 \log \frac{1}{|z|} \, dA(z).$$
  Comparing this statement with the polar-series computation in `main.tex`, lines 241–244 highlights two discrepancies:
  1. **Missing exponent $2$ on the left-hand side**: Line 244 evaluates the right-hand side to $|f(0)|^2 + \sum_{n=1}^\infty (|a_n|^2 + |b_n|^2)$, which equals $\|f\|_{H_h^2}^2 = |a_0|^2 + \sum_{n=1}^\infty (|a_n|^2 + |b_n|^2)$ (under $b_0 = 0$) rather than the unsquared norm $\|f\|_{H_h^2}$. For the constant function $f(z) = 2$ (`HarmonicHardySpace.const 2`), $\|f\|_{H_h^2} = 2$ while the right-hand side equals $|f(0)|^2 + 0 = 4$.
  2. **Meaning of $|f'(z)|^2$ for non-holomorphic harmonic functions**: A non-holomorphic harmonic function $f = h + \overline{g}$ is not complex-differentiable. In `main.tex`, line 241, the angular integral of $|f'(r e^{i\theta})|^2$ is expanded as $\sum_{n=1}^\infty n^2 (|a_n|^2 + |b_n|^2) r^{2n-2}$, which is the radial Parseval sum of the squared planar Wirtinger derivatives
     $$|\partial_z f(z)|^2 + |\partial_{\bar z} f(z)|^2 = |h'(z)|^2 + |g'(z)|^2.$$
     If $|f'(z)|^2$ is instead read as the complex derivative $|\mathrm{deriv}\,f(z)|^2$ or as $|\partial_z f(z)|^2$ alone, then for $f(z) = \overline{z}$ (`HarmonicHardySpace.antiMonomial 1 le_rfl`) one gets $\|f\|_{H_h^2}^2 = 1$ whereas the right-hand side evaluates to $0$. Likewise, if $f'(z)$ is read as the sum $h'(z) + \overline{g'(z)}$, then for $f(z) = z + \overline{z}$ (`monomial 1 + antiMonomial 1 le_rfl`) one gets $\|f\|_{H_h^2}^2 = 2$ whereas $|f(0)|^2 + 2 \int_{\mathbb{D}} |h'(z) + \overline{g'(z)}|^2 \log(1 / |z|) \, dA(z) = 4$.
- **Lean counterexamples** (in `namespace Papers.arxiv_2410_22045`):
  - `littlewoodPaley_unsquared_counterexample` (`Papers/arxiv_2410_22045/LittlewoodPaley.lean`)
  - `littlewoodPaley_complex_deriv_counterexample` (`Papers/arxiv_2410_22045/LittlewoodPaley.lean`)
  - `littlewoodPaley_formal_sum_deriv_counterexample` (`Papers/arxiv_2410_22045/LittlewoodPaley.lean`)
- **Repaired Lean declarations** (in `namespace Papers.arxiv_2410_22045`):
  - `HarmonicHardySpace.norm_sq_eq_littlewoodPaley`, `HarmonicHardySpace.norm_sq_eq_littlewoodPaley_of_eqOn`, and holomorphic specialization `HarmonicHardySpace.norm_sq_eq_littlewoodPaley_analytic` (`Papers/arxiv_2410_22045/LittlewoodPaley.lean`)

---

### 3. Constant Term Adjustment $-1$ in the Reproducing Kernel and Kernel Norm

- **Source location (`arXiv:2410.22045v1`)**:
  - Section 4, Theorem 4.2 (`main.tex`, lines 275–309) and kernel norm display (`main.tex`, lines 311–314).
- **Note**:
  Theorem 4.2 writes the reproducing kernel for $\alpha \in \mathbb{D}$ as
  $$K_\alpha^{\mathrm{raw}}(z) = \frac{1}{1 - \overline{\alpha} z} + \frac{1}{1 - \alpha \overline{z}}$$
  and line 313 computes its squared norm as $\frac{2}{1 - |\alpha|^2}$ by summing both geometric series $\sum (\overline{\alpha} z)^n$ and $\sum (\alpha \overline{z})^n$ from $n = 0$ (`main.tex`, lines 300–306). Because elements of $H_h^2(\mathbb{D})$ satisfy the canonical normalization $b_0 = 0$ ($g(0) = 0$), the anti-analytic part of the reproducing kernel has zero constant term and sums over $n \ge 1$:
  $$K_\alpha(z) = \sum_{n=0}^\infty (\overline{\alpha} z)^n + \sum_{n=1}^\infty (\alpha \overline{z})^n = \frac{1}{1 - \overline{\alpha} z} + \frac{1}{1 - \alpha \overline{z}} - 1 = \frac{1 - |\alpha|^2 |z|^2}{|1 - \overline{\alpha} z|^2},$$
  with squared norm
  $$\|K_\alpha\|_{H_h^2}^2 = K_\alpha(\alpha) = 1 + 2 \sum_{n=1}^\infty |\alpha|^{2n} = \frac{1 + |\alpha|^2}{1 - |\alpha|^2}.$$
  If one instead forms the element $K_\alpha^{\mathrm{raw}} = K_\alpha + 1 \in H_h^2(\mathbb{D})$ whose evaluation on $\mathbb{D}$ equals $\frac{1}{1 - \overline{\alpha} z} + \frac{1}{1 - \alpha \overline{z}}$ (absorbing the extra constant $1$ into $a_0 = 2$), then for the constant function $f \equiv 1$ (`HarmonicHardySpace.const 1`) and every $\alpha \in \mathbb{D}$ one has $\langle K_\alpha^{\mathrm{raw}}, 1 \rangle = 2 \neq 1 = f(\alpha)$ (under Mathlib's conjugate-linear-in-first-slot inner product convention, matching the paper's $\langle 1, K_\alpha^{\mathrm{raw}} \rangle = 2 \neq 1$), so the reproducing identity fails; moreover, at $\alpha = 0$ its squared norm in $H_h^2(\mathbb{D})$ is $\|K_0^{\mathrm{raw}}\|_{H_h^2}^2 = |2|^2 = 4 \neq \frac{2}{1 - |0|^2} = 2$.
- **Lean counterexamples** (in `namespace Papers.arxiv_2410_22045`):
  - `HarmonicHardySpace.inner_unadjustedKernel_const_one_ne_eval` (`Papers/arxiv_2410_22045/Kernel.lean`)
  - `HarmonicHardySpace.norm_unadjustedKernel_zero_sq_ne` (`Papers/arxiv_2410_22045/Kernel.lean`)
- **Repaired Lean declarations** (in `namespace Papers.arxiv_2410_22045`):
  - `HarmonicHardySpace.reproducingKernel`, `HarmonicHardySpace.reproducingKernel_apply`, `HarmonicHardySpace.reproducingKernel_apply_eq_poisson`, `HarmonicHardySpace.inner_reproducingKernel`, `HarmonicHardySpace.eq_reproducingKernel_iff`, `HarmonicHardySpace.reproducingKernel_eq_rkhs_kerFun`, and `HarmonicHardySpace.norm_reproducingKernel_sq` (`Papers/arxiv_2410_22045/Kernel.lean`)

## Source & Attribution

- **Title**: *Hilbert Space of Complex-Valued Harmonic Functions in the Unit Disc*
- **Author(s)**: Tseganesh Getachew Gebrehana and Hunduma Legesse Geleta (Department of Mathematics, College of Natural and Computational Sciences, Addis Ababa University)
- **Copyright**: Copyright © 2024 Tseganesh Getachew Gebrehana and Hunduma Legesse Geleta (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2410.22045 (`arXiv:2410.22045v1`, posted 2024-10-29); arXiv math.CV (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/; full legal code at https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided "as-is" and "as-available" without warranties or representations of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2410_22045.lean` and `Papers/arxiv_2410_22045/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:2410.22045v1`, translating and verifying the paper's definitions, theorems, and proofs in Lean 4 and recording statement adjustments in `## Formalization Notes`. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope & Foundations

Every definition, theorem, corollary, and displayed identity in Sections 1–4 of `arXiv:2410.22045v1` is formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems, no unproven conjecture hypotheses, and no omitted sections. All paper declarations reside inside `namespace Papers.arxiv_2410_22045`.

The formalization builds directly on Mathlib's open unit disc `Metric.ball (0 : ℂ) 1`, planar harmonic functions (`InnerProductSpace.HarmonicOnNhd`), sequence spaces (`lp (fun _ : ℕ ↦ ℂ) 2`), reproducing kernel Hilbert spaces (`RKHS`), circle averages (`Real.circleAverage`), and planar Lebesgue measure (`MeasureTheory.volume`), together with planar Wirtinger derivatives and harmonic decomposition on discs from `PaperLib.Analysis.HarmonicMapping.Basic` (`Complex.planarWirtingerDeriv`, `Complex.planarWirtingerDerivBar`).

## Section-to-Module Mapping

| Source section (`arXiv:2410.22045v1`) | Lean module | Main formalized results (`Papers.arxiv_2410_22045.*`) |
|:--- |:--- |:--- |
| Sections 1–2 (`main.tex`, lines 90–144): Harmonic decomposition, canonical coefficients, and space definition | `Papers/arxiv_2410_22045/Defs.lean` | `MemHarmonicHardySpace`, `eq_of_hasSum_add_conj_unitDisc`, `memHarmonicHardySpace_restrict_iff_harmonicOnNhd`, `HarmonicHardySpace`, `HarmonicHardySpace.ofCoeffs`, `HarmonicHardySpace.diskFunction`, `AddCommGroup`, `Module ℂ`, and `exists_unnormalized_zero_harmonic_nonzero_coeff_sum` |
| Section 2 (`main.tex`, lines 106–153): Series norm, inner product, $\ell^2$ isomorphism, and Hilbert/RKHS structure | `Papers/arxiv_2410_22045/HilbertSpace.lean` | `HarmonicHardySpace.isNorm_harmonicHardySpace`, `norm_eq_sqrt_tsum`, `norm_sq_eq_tsum`, `inner_eq_tsum`, `equivLp : HarmonicHardySpace ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2`, `CompleteSpace`, `RKHS`, and canonical basis/component projections |
| Section 3, Theorem 3.1 (`main.tex`, lines 156–203): Radial $L^2$ integral means $M_2(f, r)$ and bounded-means characterization | `Papers/arxiv_2410_22045/IntegralMeans.lean` | `harmonicIntegralMeanSq`, `harmonicIntegralMean`, `harmonicIntegralMeanSq_eq_circleAverage`, `HarmonicHardySpace.harmonicIntegralMeanSq_diskFunction_eq_tsum`, `HarmonicHardySpace.tendsto_harmonicIntegralMean_diskFunction`, `memHarmonicHardySpace_domRestrict_iff_bdd_harmonicIntegralMean`, and `exists_unnormalized_harmonicIntegralMeanSq_ne_tsum` |
| Section 3, Corollary 3.2 (`main.tex`, lines 204–215): Bounded harmonic space $H_h^\infty(\mathbb{D})$ and strict inclusion into $H_h^2(\mathbb{D})$ | `Papers/arxiv_2410_22045/BoundedHarmonic.lean` | `MemBoundedHarmonicSpace`, `BoundedHarmonicSpace`, `MemBoundedHarmonicSpace.memHarmonicHardySpace`, `BoundedHarmonicSpace.toHarmonicHardySpaceCLM`, `BoundedHarmonicSpace.instCompleteSpace`, `BoundedHarmonicSpace.exists_norm_gt_norm_sq`, and `exists_memHarmonicHardySpace_not_memBoundedHarmonicSpace` |
| Section 3, Theorem 3.3 (`main.tex`, lines 216–250): Harmonic Littlewood–Paley identity | `Papers/arxiv_2410_22045/LittlewoodPaley.lean` | `normalizedAreaMeasure`, `normalizedAreaMeasure_unitDisc`, `integral_pow_mul_log_inv_Ioo`, `HarmonicHardySpace.integrableOn_littlewoodPaley`, `HarmonicHardySpace.norm_sq_eq_littlewoodPaley`, `norm_sq_eq_littlewoodPaley_of_eqOn`, and `norm_sq_eq_littlewoodPaley_analytic` |
| Section 4, Theorems 4.1 & 4.2 and kernel norm (`main.tex`, lines 252–315): Pointwise growth estimates and reproducing kernel on $H_h^2(\mathbb{D})$ | `Papers/arxiv_2410_22045/Kernel.lean` | `HarmonicHardySpace.norm_apply_le_add_norm_components_div_sqrt`, `norm_apply_le_two_mul_norm_div_sqrt`, `norm_apply_le_sharp`, `reproducingKernel`, `reproducingKernel_apply`, `reproducingKernel_apply_eq_poisson`, `inner_reproducingKernel`, `eq_reproducingKernel_iff`, `reproducingKernel_eq_rkhs_kerFun`, `norm_reproducingKernel_sq`, and `geometricHarmonicWitness` |
| Top-level re-export | `Papers/arxiv_2410_22045.lean` | Publicly imports and re-exports `Defs`, `HilbertSpace`, `IntegralMeans`, `BoundedHarmonic`, `LittlewoodPaley`, and `Kernel` |
