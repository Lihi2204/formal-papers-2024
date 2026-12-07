# When Is the Gromov–Hausdorff Distance Between Finite-Dimensional Space and Its Subset Finite?

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of I. N. Mikhailov and A. A. Tuzhilin, *"When the Gromov-Hausdorff distance between finite-dimensional space and its subset is finite?"* (`arXiv:2411.13539v1`).

## Source & Attribution

- **Title**: When the Gromov-Hausdorff distance between finite-dimensional space and its subset is finite?
- **Authors**: I. N. Mikhailov and A. A. Tuzhilin
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the authors under the CC0 1.0 Universal Public Domain Dedication (`2024-11-20`).
- **Source**: https://arxiv.org/abs/2411.13539 (`arXiv:2411.13539v1`, `math.MG`, 2024-11-20)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication — https://creativecommons.org/publicdomain/zero/1.0/ (legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided on an "as-is" basis without warranties of any kind (see Section 4(b) of CC0 1.0, https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2411_13539.lean` and `Papers/arxiv_2411_13539/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint. No endorsement by or affiliation with the original authors is implied.

## Mathematical Scope

This formalization covers all definitions, claims, theorems, corollaries, and examples of `arXiv:2411.13539v1` in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all paper declarations scoped inside `namespace Papers.arxiv_2411_13539`, zero `sorry`s, zero external `megatheorem` axioms, and zero conditional conjecture assumptions:

1. **Metric realizations, correspondences, and unbounded Gromov–Hausdorff distance**:
   - The extended Gromov–Hausdorff distance `Metric.realizationEGHDist` on arbitrary (possibly unbounded) metric spaces defined via ambient metric realizations `Metric.IsMetricRealization`, its exact equivalence with the correspondence distortion infimum $2\,\mathrm{d}_{GH}(X, Y) = \inf_{R \in \mathcal{R}(X, Y)} \mathrm{dis}(R)$, subadditivity of distortion under relational composition, the $c$-close-pair correspondence construction, and the diameter-difference lower bound $\mathrm{d}_{GH}(X, Y) \ge \frac{1}{2}|\mathrm{diam}(X) - \mathrm{diam}(Y)|$.
2. **Euclidean Gromov–Hausdorff distance and Mémoli's inequality**:
   - The Euclidean Gromov–Hausdorff distance `EuclideanGeometry.euclideanHausdorffEDist` and `EuclideanGeometry.euclideanHausdorffDist` on subsets of $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`), Mémoli's quantitative quadratic-root bound $\mathrm{d}_{GH}(X, Y) \le \mathrm{d}_{EH}(X, Y) \le C_n M^{1/2} \mathrm{d}_{GH}(X, Y)^{1/2}$ proved unconditionally via inductive orthogonal projection and Householder reflection, and its extension from nonempty compact subsets to nonempty bounded subsets via closure invariance.
3. **Main characterization in $\mathbb{R}^n$**:
   - For every $n \in \mathbb{N}$ and every subset $A \subseteq \mathbb{R}^n$, let $t = \sup\{r \in \mathbb{R} : \exists x \in \mathbb{R}^n,\, B_r(x) \subseteq \mathbb{R}^n \setminus A\}$ (`Papers.arxiv_2411_13539.emptyBallSupRadius A` in `EReal`). We prove that $\mathrm{d}_{GH}(\mathbb{R}^n, A) < \infty$ holds if and only if $t < \infty$, equivalently if and only if $A$ is an $\varepsilon$-net (`Metric.IsNet A`) in $\mathbb{R}^n$ for some $\varepsilon > 0$.
4. **Infinite-dimensional counterexample in $\ell^2$**:
   - In the genuine sequence Hilbert space $\ell^2(\mathbb{N}, \mathbb{R}) = \mathrm{lp}\;(\text{fun } \_ : \mathbb{N} \mapsto \mathbb{R})\;2$, the closed hyperplane $A = \{x \in \ell^2 : x_0 = 0\}$ (`Papers.arxiv_2411_13539.ellTwoZeroFirst`) is isometric to $\ell^2$ via the right shift (so $\mathrm{d}_{GH}(\ell^2, A) = 0 < \infty$), yet $\mathrm{d}_H(\{(\varepsilon, 0, \dots)\}, A) \ge \varepsilon$ for every $\varepsilon > 0$, so $A$ is not an $\varepsilon$-net for any $\varepsilon > 0$ and admits arbitrarily large disjoint closed balls in its complement.

## Section-to-Module Mapping

| Source section (`arXiv:2411.13539v1`) | Lean module | Key declarations (in `Papers.arxiv_2411_13539`) |
|:--- |:--- |:--- |
| Section 2: Preliminaries (Definitions 1–7, Claims 1–4, Theorem 2.1 `\label{theorem:ineqMemoli}`, Corollary 1 `\label{corMemoli}`) | `Papers.arxiv_2411_13539.Preliminaries` (building on `PaperLib.Topology.MetricSpace.ExtendedGH` and `PaperLib.Geometry.Euclidean.EuclideanGH`) | `hausdorffEDist_eq_iInf_pos_thicken`, `Metric.IsMetricRealization`, `ghEDist_eq_iInf_pos_isMetricRealization`, `two_mul_ghEDist_le_edistortion`, `isCorrespondence_and_distortion_comp_le`, `isCorrespondence_and_distortion_closePairs_le`, `isBounded_and_abs_diam_sub_le_two_mul_ghEDist`, `ghEDist_le_euclideanHausdorff_and_memoli_of_isCompact`, `ghEDist_le_euclideanHausdorff_and_memoli_of_isBounded` |
| Abstract & Section 3: The main theorem (Theorem 3.1 `\label{thm:main}`) | `Papers.arxiv_2411_13539.MainTheorem` | `emptyBallSupRadius`, `ballCone`, `exists_mem_ballCone_annulus_of_ghEDist_lt_top`, `ghEDist_euclideanSpace_lt_top_iff_emptyBallSupRadius_lt_top`, `ghEDist_euclideanSpace_lt_top_iff_isNet`, `planarIntLattice`, `planarFirstAxisLine` |
| Section 3: Infinite-dimensional counterexample (Example 3.1 `\label{examplel2}`) | `Papers.arxiv_2411_13539.Counterexample` | `ellTwoZeroFirst`, `ellTwoIsometryEquivZeroFirst`, `ghEDist_ellTwo_ellTwoZeroFirst`, `ofReal_le_hausdorffEDist_singleton_ellTwoFirstAxis_of_pos`, `not_isNet_ellTwoZeroFirst`, `ellTwo_ghEDist_lt_top_and_not_isNet` |
| Paper umbrella | `Papers.arxiv_2411_13539` (`Papers/arxiv_2411_13539.lean`) | Re-exports `Preliminaries`, `MainTheorem`, and `Counterexample` |
