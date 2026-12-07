# Subinvariant Metric Functionals for Nonexpansive Mappings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Armando W. Gutiérrez and Olavi Nevanlinna, *"Subinvariant metric functionals for nonexpansive mappings"* (`arXiv:2407.04234v1`, published in *Numerical Functional Analysis and Optimization* (2025), 1–18, DOI: [`10.1080/01630563.2025.2528908`](https://doi.org/10.1080/01630563.2025.2528908)).

## Scope

- **Source version**: `arXiv:2407.04234v1` (5 July 2024; single-file source `main.tex`).
- **Coverage**: Formalizes all definitions, theorems, propositions, corollaries, examples, and remarks across Sections 1–5 of `arXiv:2407.04234v1`:
  - Pointwise metric functional compactification $E^\diamondsuit$ and subset closures $X^\diamondsuit$, subinvariant functionals, and fixed-point equivalences for internal metric functionals (Section 1).
  - Commuting averaged and polynomial affine nonexpansive families and the affine right-shift isometry on $c_0$, $\ell^1$, $\ell^2$, and $\ell^\infty$ (Section 2).
  - Existence of common subinvariant metric functionals for commuting affine families via iterated Cesàro averages and the Kohlberg–Neyman asymptotic escape rate, and for general commuting nonexpansive families with asymptotically regular orbits (Section 3 & Section 5).
  - Common fixed points for commuting affine nonexpansive families preserving bounded subsets of $\ell_p(\mathbb{N})$ ($1 \le p < \infty$), and fixed points for subinvariant metric functionals on weakly compact subsets of Opial Banach spaces (Section 3 & Section 5).
  - Explicit classifications on $\ell_p(\mathbb{N})$ and $\ell_1(\mathbb{N})$, shift behavior on $\ell_2$ vs. $\ell_1$, the zero-free property ($\mathrm{ZFP}$) and unique minimizer property ($\mathrm{UMP}$), $\ell_p$-direct sums $A \oplus_p B$, closed balls and cones, Busemann ray functionals, uniformly smooth asymptotic linear functionals, $\mathcal{B}(S)$, $\mathcal{C}(K)$, Radon–Riesz Banach spaces, Opial spaces, and $\Delta$-convergence in uniformly convex Banach spaces (Section 4).
- **Statement discrepancies and standing hypotheses**: Three mathematical statement discrepancies in `arXiv:2407.04234v1` (Example 2.2 on $\ell^\infty$, the converse of Theorem 4.16 without infinite dimensionality, and the Remark after Definition 4.23 without sequence boundedness) are documented and accompanied by compiling Lean counterexamples in `## Formalization Notes`. Standard non-degeneracy and nonemptiness hypotheses (`Nontrivial X` in Proposition 4.6, `Nonempty S` in Proposition 4.17, `Nonempty K` in Proposition 4.18, and `Nontrivial E` in Proposition 4.20) are stated explicitly alongside boundary witnesses (`unit_ump_and_not_zfp`, `empty_continuousMap_not_hasZeroFreeProperty`, and `punit_closedBall_not_hasZeroFreeProperty`).

## Formalization Notes

The notes below record three mathematical statement discrepancies identified while formalizing Armando W. Gutiérrez and Olavi Nevanlinna, *"Subinvariant metric functionals for nonexpansive mappings"* (`arXiv:2407.04234v1`, 5 July 2024; `main.tex`). Each item below is backed by a compiling Lean 4 counterexample on genuine mathematical spaces satisfying all standing assumptions of the paper, alongside the amended theorem in our formalization.

### 1. Uniqueness of Subinvariant Metric Functionals for the Right Shift on $\ell^\infty$

- **Source location**: Section 2, Example 2.2, `arXiv:2407.04234v1` (`main.tex`, lines 287–290).
- **Source statement**: For $T : \ell^\infty \to \ell^\infty$ defined by $T(x_1, x_2, x_3, \dots) = (1, x_1, x_2, x_3, \dots)$, the text states that $z = (1, 1, 1, \dots)$ is the unique fixed point in $\ell^\infty$ and that *"$\mathbf{h}_z$ is a unique subinvariant metric functional."*
- **Note**: By Proposition 1.4, $\mathbf{h}_z$ is the unique *internal* subinvariant metric functional in $(\ell^\infty)^\diamondsuit$. However, $(\ell^\infty)^\diamondsuit$ also contains non-internal subinvariant metric functionals. Specifically, for basepoint $o = 0$, the iterates $a_n = T^{n+1} 0 = (\underbrace{1, \dots, 1}_{n+1}, 0, 0, \dots)$ satisfy $\|a_n\|_\infty = 1$ and $a_{n+1} = T a_n$, so their internal metric functionals $\mathbf{h}_{a_n}(x) = \|x - a_n\|_\infty - 1$ converge pointwise to a metric functional $\mathbf{h} \in (\ell^\infty)^\diamondsuit$. Because $T$ is an isometry, $\mathbf{h}_{a_{n+1}}(Tx) = \mathbf{h}_{a_n}(x)$ for all $x \in \ell^\infty$, whence $\mathbf{h}(Tx) = \mathbf{h}(x)$ for all $x \in \ell^\infty$ (so $\mathbf{h}$ is subinvariant for $T$). Yet at $y = 2z = (2, 2, \dots) \in \ell^\infty$, $\mathbf{h}_{a_n}(2z) = 2 - 1 = 1$ for every $n$, giving $\mathbf{h}(2z) = 1 \ne 0 = \|2z - z\|_\infty - \|z\|_\infty = \mathbf{h}_z(2z)$.
- **Formalization & counterexample**:
  - Counterexample (`Papers.arxiv_2407_04234.exists_ne_subinvariant_metricFunctional_shiftOneLInf` in [`Foundations.lean`](Papers/arxiv_2407_04234/Foundations.lean)): exhibits $h \in \mathrm{metricFunctionalSpace}\ (0 : \ell^\infty(\mathbb{N}))$ with `IsSubinvariant shiftOneLInf h` and `h ≠ internalMetricFunctional 0 constOneLInf`.
  - Sharp internal uniqueness (`Papers.arxiv_2407_04234.isSubinvariant_internal_shiftOneLInf_iff` in [`Foundations.lean`](Papers/arxiv_2407_04234/Foundations.lean)): `IsSubinvariant shiftOneLInf (internalMetricFunctional 0 w) ↔ w = constOneLInf`.

### 2. Infinite Dimensionality in the Converse of the Uniform Smoothness Theorem

- **Source location**: Section 4.2, Theorem 4.16 (converse direction), `arXiv:2407.04234v1` (`main.tex`, lines 927–930 and 958–965).
- **Source statement**: For any uniformly smooth Banach space $E$ and any $u^* \in B_{E^*}$, Theorem 4.16 asserts the existence of a sequence $(a_n)$ in $E$ such that $\mathbf{h}_{a_n}(x) \to \langle x, u^* \rangle$ for all $x \in E$.
- **Note**: The proof selects a sequence $(f_n^*)$ in the dual unit sphere $S_{E^*}$ converging weakly to $0$, which requires $E^*$ (equivalently $E$) to be infinite-dimensional. When $\dim E < \infty$, the weak and norm topologies on $E^*$ coincide, so $S_{E^*}$ is norm-compact and contains no weakly null sequence. In particular, on the one-dimensional uniformly smooth real Banach space $E = \mathbb{R}$, the functional $u^* = 0$ satisfies $\|u^*\| = 0 \le 1$, whereas for every $a \in \mathbb{R}$, either $|\mathbf{h}_a(1)| = ||1 - a| - |a|| = 1$ (when $a \le 0$ or $a \ge 1$) or $|\mathbf{h}_a(-1)| = ||-1 - a| - |a|| = 1$ (when $0 < a < 1$). Consequently, no sequence $(a_n)$ in $\mathbb{R}$ can satisfy $\mathbf{h}_{a_n}(x) \to 0$ simultaneously at $x = 1$ and $x = -1$.
- **Formalization & counterexample**:
  - Counterexample (`Papers.arxiv_2407_04234.real_not_exists_seq_tendsto_zero_dual` in [`ConesAndSmoothness.lean`](Papers/arxiv_2407_04234/ConesAndSmoothness.lean)): proves `NormedSpace.IsUniformlySmooth ℝ ∧ ‖(0 : StrongDual ℝ ℝ)‖ ≤ 1 ∧ ¬ ∃ a : ℕ → ℝ, ∀ x : ℝ, Tendsto (fun n ↦ Metric.metricFunctional 0 (a n) x) atTop (𝓝 ((0 : StrongDual ℝ ℝ) x))`.
  - Amended theorem (`Papers.arxiv_2407_04234.uniformlySmooth_exists_seq_tendsto_dual` in [`ConesAndSmoothness.lean`](Papers/arxiv_2407_04234/ConesAndSmoothness.lean)): establishes the sequential approximation under `¬ FiniteDimensional ℝ E`.

### 3. Sequence Boundedness in the Coincidence of $\Delta$-Convergence and Weak Convergence

- **Source location**: Section 4.3, Definition 4.23 and the following Remark, `arXiv:2407.04234v1` (`main.tex`, lines 1153–1169).
- **Source statement**: Definition 4.23 defines $\Delta$-convergence for an arbitrary sequence $(a_n)$ in a Banach space $E$ by requiring $\limsup_{n \to \infty} (\|a_n - a\| - \|a_n - x\|) \le 0$ for all $x \in E$, without assuming $(a_n)$ is bounded. The immediately following Remark states without a boundedness hypothesis that weak convergence and $\Delta$-convergence coincide on Banach spaces that have Opial's property and are both uniformly smooth and uniformly convex (citing Solimini and Tintarev, *J. Convex Anal.* 22 (2015), Theorem 3.19, where $\Delta$-convergence is restricted to bounded sequences).
- **Note**: Without boundedness of $(a_n)$, $\Delta$-convergence does not imply weak convergence even on $E = \ell^2(\mathbb{N})$ (which has Opial's property and is both uniformly smooth and uniformly convex). For the unbounded sequence $a_n = n e_n$ ($n \ge 0$) in $\ell^2(\mathbb{N})$ and $a = 0$, every $x = (x_k)_{k \ge 0} \in \ell^2(\mathbb{N})$ satisfies
  $$
  \|a_n - 0\|_2 - \|a_n - x\|_2 = n - \sqrt{n^2 - 2n x_n + \|x\|_2^2} = \frac{2n x_n - \|x\|_2^2}{n + \sqrt{n^2 - 2n x_n + \|x\|_2^2}} \xrightarrow{n \to \infty} 0
  $$
  (as a genuine finite real limit, since $x_n \to 0$). Thus $(a_n)$ is $\Delta$-convergent to $0$ under Definition 4.23, whereas $\|a_n\|_2 = n \to \infty$ so $(a_n)$ is unbounded and does not converge weakly to $0$.
- **Formalization & counterexample**:
  - Counterexample (`Papers.arxiv_2407_04234.not_tendsto_weak_of_deltaConvergesTo_unbounded` in [`ConvexityAndDelta.lean`](Papers/arxiv_2407_04234/ConvexityAndDelta.lean)): exhibits $a_n = (n : \mathbb{R}) \cdot e_n$ in $\ell^2(\mathbb{N})$ satisfying `DeltaConvergesTo a 0`, `¬ Bornology.IsBounded (Set.range a)`, and `¬ Tendsto (fun n ↦ toWeakSpace ℝ E (a n)) atTop (𝓝 (toWeakSpace ℝ E 0))`.
  - Amended theorem (`Papers.arxiv_2407_04234.deltaConvergesTo_iff_tendsto_weak_of_opial_uniformlySmooth_uniformlyConvex` in [`ConvexityAndDelta.lean`](Papers/arxiv_2407_04234/ConvexityAndDelta.lean)): establishes `DeltaConvergesTo a xbar ↔ Tendsto (fun n ↦ toWeakSpace ℝ E (a n)) atTop (𝓝 (toWeakSpace ℝ E xbar))` for every bounded sequence `Bornology.IsBounded (Set.range a)`.

## Source & Attribution

- **Title**: *Subinvariant metric functionals for nonexpansive mappings*
- **Author(s)**: Armando W. Gutiérrez, Olavi Nevanlinna
- **Copyright**: Copyright © 2024 Armando W. Gutiérrez, Olavi Nevanlinna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.04234 (`arXiv:2407.04234v1`); DOI: https://doi.org/10.1080/01630563.2025.2528908; *Numerical Functional Analysis and Optimization* (2025), 1–18
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

The formalization is exported through [`Papers/arxiv-2407.04234.lean`](Papers/arxiv_2407_04234/) and organized into five modules under `Papers.arxiv_2407_04234`:

1. [`Papers.arxiv_2407_04234.Foundations`](Papers/arxiv_2407_04234/Foundations.lean) — Pointwise metric functionals, compactification $E^\diamondsuit$ and subset closures $X^\diamondsuit$, subinvariance, fixed-point equivalence on internal functionals, commuting averaged/polynomial affine families, and the shift operator on $c_0$, $\ell^1$, $\ell^2$, and $\ell^\infty$ (Sections 1–2).
2. [`Papers.arxiv_2407_04234.MainResults`](Papers/arxiv_2407_04234/MainResults.lean) — Minimal displacement, Kohlberg–Neyman escape rate, common subinvariant metric functionals for commuting affine and general nonexpansive families, common fixed points in $\ell_p(\mathbb{N})$ ($1 \le p < \infty$), and fixed points on weakly compact sets in Opial Banach spaces (Sections 3 and 5).
3. [`Papers.arxiv_2407_04234.LpAndDirectSums`](Papers/arxiv_2407_04234/LpAndDirectSums.lean) — Metric functional classifications on $\ell_p(\mathbb{N})$ ($1 < p < \infty$) and $\ell_1(\mathbb{N})$, shift contrast on $\ell_2$ vs. $\ell_1$, unilateral forward shift on $\ell_2$, zero-free property ($\mathrm{ZFP}$), unique minimizer property ($\mathrm{UMP}$), and $\ell_p$-direct sums $A \oplus_p B$ (Section 4.0–4.1).
4. [`Papers.arxiv_2407_04234.ConesAndSmoothness`](Papers/arxiv_2407_04234/ConesAndSmoothness.lean) — Closed balls and cones, Busemann ray functionals and smooth-sphere formula, $\ell^1_2$ and uniformly convex corner spaces, asymptotic linear functionals in uniformly smooth Banach spaces, $\mathcal{B}(S)$, and $\mathcal{C}(K)$ (Section 4.2).
5. [`Papers.arxiv_2407_04234.ConvexityAndDelta`](Papers/arxiv_2407_04234/ConvexityAndDelta.lean) — Radon–Riesz property, weakly compact unit balls, Opial's property and $\mathrm{UMP}$ on weakly compact sets, $\Delta$-convergence and weak convergence, Lim's compactness theorem, and unique minimizers in uniformly convex Banach spaces (Section 4.3).

### Section-to-Declaration Correspondence

| Paper Reference (`arXiv:2407.04234v1`) | Module | Lean Declaration(s) |
|:--- |:--- |:--- |
| Section 1, Definition 1.1 | `Foundations` | `internalMetricFunctional`, `metricFunctionalSpace`, `subsetMetricFunctionalSpace` |
| Section 1, Proposition 1.2 & Extension | `Foundations` | `injective_internalMetricFunctional`, `continuous_internalMetricFunctional`, `isCompact_metricFunctionalSpace`, `t2Space_metricFunctionalSpace`, `subsetMetricFunctionalSpace_subset`, `restrict_subsetMetricFunctionalSpace_mem`, `extend_subsetMetricFunctionalSpace_mem` |
| Section 1, Definition 1.3 | `Foundations` | `IsSubinvariant` |
| Section 1, Proposition 1.4 | `Foundations` | `isFixedPt_of_isSubinvariant_internal`, `isSubinvariant_internal_of_isFixedPt`, `isSubinvariant_internal_iff_isFixedPt` |
| Section 2, Example 2.1 | `Foundations` | `averagedAffineMap`, `commute_averagedAffineMap`, `lipschitzWith_one_averagedAffineMap`, `polyResidual`, `polyAffineMap`, `commute_polyAffineMap`, `lipschitzWith_one_polyAffineMap` |
| Section 2, Example 2.2 | `Foundations` | `shiftOneSeq`, `shiftOneC0`, `shiftOneL1`, `shiftOneL2`, `shiftOneLInf`, `constOneLInf`, `existsUnique_fixedPt_shiftOneLInf`, `isSubinvariant_internal_shiftOneLInf_iff`, `exists_ne_subinvariant_metricFunctional_shiftOneLInf`, `ex2L1Subinvariant`, `ex2C0Subinvariant` |
| Section 3, Minimal displacement | `MainResults` | `minimalDisplacement`, `minimalDisplacement_def`, `minimalDisplacement_nonneg`, `minimalDisplacement_le` |
| Section 3 & 5, Theorem 3.1 | `MainResults` | `exists_subinvariant_of_commuting_affine`, `exists_subinvariant_of_commuting_affine_zero` |
| Section 3, Remark 3.2 | `MainResults` | `kohlbergNeyman_escapeRate`, `minimalDisplacement_eq_zero_of_tendsto_div_zero`, `minimalDisplacement_eq_zero_of_isBounded` |
| Section 3 & 5, Theorem 3.3 | `MainResults` | `exists_subinvariant_of_commuting_nonexpansive`, `exists_subinvariant_of_commuting_nonexpansive_zero` |
| Section 3 & 5, Corollary 3.4 | `MainResults` | `exists_common_fixedPt_lp_of_bounded`, `exists_common_fixedPt_lp_ofReal_of_bounded` |
| Section 3 & 5, Theorem 3.5 | `MainResults` | `exists_fixedPt_of_subinvariant_metricFunctional`, `exists_mem_fixedPt_of_subinvariant_subsetMetricFunctional` |
| Section 4, Theorem 4.1 | `LpAndDirectSums` | `lpMetricFunctional_classification`, `lpSubsetMetricFunctional_of_isBounded` |
| Section 4, Theorem 4.2 | `LpAndDirectSums` | `l1MetricFunctional_classification`, `l1SubsetMetricFunctional_of_isBounded` |
| Section 4, Proposition 4.3 | `LpAndDirectSums` | `shiftOneLp`, `shiftOneL2_subinvariant_eq_zero`, `ex43L1Functional`, `shiftOneL1_infinitely_many_nontrivial_subinvariant` |
| Section 4, Remark after Prop. 4.3 | `LpAndDirectSums` | `forwardShiftL2`, `existsUnique_fixedPt_forwardShiftL2`, `lpRadialMetricFunctional_two_zero_invariant`, `lpRadialMetricFunctional_two_zero_mem_metricFunctionalSpace` |
| Section 4.1, Definitions 4.4 & 4.5 | `LpAndDirectSums` | `HasZeroFreeProperty`, `HasUniqueMinimizerProperty` |
| Section 4.1, Proposition 4.6 | `LpAndDirectSums` | `ump_implies_zfp`, `unit_ump_and_not_zfp` |
| Section 4.1, Proposition 4.7 | `LpAndDirectSums` | `LpSum`, `mem_metricFunctionalSpace_lpSum_one_iff`, `hasZeroFreeProperty_lpSum_one_iff`, `hasUniqueMinimizerProperty_lpSum_one_iff` |
| Section 4.1, Proposition 4.8 | `LpAndDirectSums` | `lpSum_proj_snd_mem_metricFunctionalSpace` |
| Section 4.1, Example 4.9 | `LpAndDirectSums` | `hasZeroFreeProperty_l1_lpSum_l2_iff` |
| Section 4.2, Proposition 4.10 | `ConesAndSmoothness` | `hasZeroFreeProperty_closedBall_of_hasZeroFreeProperty` |
| Section 4.2, Proposition 4.11 | `ConesAndSmoothness` | `not_hasZeroFreeProperty_cone_of_eqOn_closedBall`, `not_hasZeroFreeProperty_cone_of_intrinsic_eqOn_closedBall`, `zero_mem_metricFunctionalSpace_cone_of_eqOn_closedBall`, `exists_mem_subsetMetricFunctionalSpace_eqOn_zero_of_cone` |
| Section 4.2, Proposition 4.12 | `ConesAndSmoothness` | `busemannRay_tendsto`, `busemannRay_isGreatest`, `busemannRay_mem_subsetMetricFunctionalSpace`, `busemannRay_smul_self` |
| Section 4.2, Example 4.13 | `ConesAndSmoothness` | `ex413_c0_int_rayless_dichotomy` |
| Section 4.2, Remark 4.14 (smooth spheres) | `ConesAndSmoothness` | `busemannRay_of_isSmoothNorm` |
| Section 4.2, Example 4.15 | `ConesAndSmoothness` | `busemannRay_l1_fin_two`, `CornerSpace`, `cornerSpace_uniformlyConvex_and_busemannRay` |
| Section 4.2, Theorem 4.16 | `ConesAndSmoothness` | `uniformlySmooth_limit_of_norm_tendsto_atTop`, `uniformlySmooth_exists_seq_tendsto_dual`, `real_not_exists_seq_tendsto_zero_dual` |
| Section 4.2, Proposition 4.17 | `ConesAndSmoothness` | `boundedFunctions_hasZeroFreeProperty`, `boundedContinuousFunctions_hasZeroFreeProperty` |
| Section 4.2, Proposition 4.18 | `ConesAndSmoothness` | `continuousMap_compact_ray_eq`, `continuousMap_compact_hasZeroFreeProperty`, `empty_continuousMap_not_hasZeroFreeProperty` |
| Section 4.3, Definition 4.19 | `ConvexityAndDelta` | `HasRadonRieszProperty`, `hasRadonRieszProperty_of_uniformConvexSpace` |
| Section 4.3, Proposition 4.20 | `ConvexityAndDelta` | `radonRiesz_weaklyCompact_closedBall_hasZeroFreeProperty`, `punit_closedBall_not_hasZeroFreeProperty` |
| Section 4.3, Definition 4.21 | `ConvexityAndDelta` | `HasOpialProperty`, `hasOpialProperty_iff_hasOpial`, `hasOpialProperty_iff_liminf` |
| Section 4.3, Proposition 4.22 | `ConvexityAndDelta` | `weaklyCompact_hasUniqueMinimizerProperty` |
| Section 4.3, Definition 4.23 & Remark | `ConvexityAndDelta` | `DeltaConvergesTo`, `deltaConvergesTo_of_tendsto_weak`, `deltaConvergesTo_iff_tendsto_weak_of_opial_uniformlySmooth_uniformlyConvex`, `not_tendsto_weak_of_deltaConvergesTo_unbounded` |
| Section 4.3, Theorem 4.24 | `ConvexityAndDelta` | `uniformlyConvex_exists_subseq_deltaConvergesTo` |
| Section 4.3, Proposition 4.25 | `ConvexityAndDelta` | `uniformlyConvex_existsUnique_minimizer_of_seq_tendsto` |

## Reusable Infrastructure

General reusable results developed alongside this paper reside in `PaperLib`:

- [`PaperLib.Geometry.Horofunction.Pointwise`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Horofunction/Pointwise.lean): Pointwise metric functional compactification `MetricFunctionalSpace`, subset closures `subsetMetricFunctionalSpace`, homeomorphism with `HorofunctionCompactification`, subinvariance, `HasZeroFreeProperty`, `HasUniqueMinimizerProperty`, Busemann rays, and norm subdifferentials.
- [`PaperLib.Analysis.NormedSpace.WeakAlphaFour`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/NormedSpace/WeakAlphaFour.lean): $\alpha_4$-property of the weak topology on normed spaces and sequential extraction from weak cluster points in arbitrary (possibly non-separable) Banach spaces.
- [`PaperLib.Analysis.NormedSpace.LpMetricFunctionals`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/NormedSpace/LpMetricFunctionals.lean): Explicit classification of metric functionals on $\ell^p(I)$ ($1 < p < \infty$), $\ell^1(I)$, and bounded subsets, together with $\mathrm{ZFP}$ for $\ell^1(I)$ and radial subinvariance characterizations.
- [`PaperLib.Analysis.FixedPoint.KohlbergNeyman`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/FixedPoint/KohlbergNeyman.lean): Minimal displacement $m(T, X)$, the Kohlberg–Neyman asymptotic escape rate theorem $\lim_{n \to \infty} \|T^n y\| / n = m(T, X)$, and $\Delta$-convergence in metric and normed spaces.

## Verification

Build and check the formalization and companion reusable modules with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2407_04234'
lake exe module-system 'Papers.arxiv_2407_04234'
```
