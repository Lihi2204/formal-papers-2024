# Expected Sliced Transport Plans (`arXiv:2410.12176v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory from *Expected Sliced Transport Plans* by Xinran Liu, Rocío Díaz Martín, Yikun Bai, Ashkan Shahbazi, Matthew Thorpe, Akram Aldroubi, and Soheil Kolouri (`arXiv:2410.12176v2`).

## Formalization Notes

The notes below record mathematical discrepancies and minor typographical adjustments encountered while formalizing `arXiv:2410.12176v2` (*Expected Sliced Transport Plans* by Xinran Liu, Rocío Díaz Martín, Yikun Bai, Ashkan Shahbazi, Matthew Thorpe, Akram Aldroubi, and Soheil Kolouri).

### 1. Slicing-Measure Hypothesis in Definition 2.6 and Theorem 2.10: $\sigma \ll \mathcal{U}(\mathbb{S}^{d-1})$ vs. $\mathrm{supp}(\sigma) = \mathbb{S}^{d-1}$

- **Compiled source location (`arXiv:2410.12176v2`)**:
  - Section 2.3, Definition 2.6 and Eq. (11) (`ExpST.tex` lines 334–341): Definition 2.6 introduces the slicing distribution $\sigma \in \mathcal{P}(\mathbb{S}^{d-1})$ assuming only full topological support $\mathrm{supp}(\sigma) = \mathbb{S}^{d-1}$ (whereas the corresponding support clause in Definition 2.4 on line 309 is `%`-commented out), and Eq. (11) defines the Expected Sliced Transport discrepancy $\mathcal{D}_p(\mu^1, \mu^2)$.
  - Section 2.3, Theorem 2.10 (`ExpST.tex` lines 372–375) and Appendix A.4, Theorem A.12 (`ExpST.tex` lines 930–944): states that $\mathcal{D}_p(\cdot, \cdot)$ is a metric on finite discrete probability measures in $\mathbb{R}^d$, arguing on lines 942–943 that when $\mu^1 = \mu^2 =: \mu$, $\gamma_\theta^{\mu, \mu} = (\mathrm{id} \times \mathrm{id})_\# \mu$ holds for all $\theta \in \mathbb{S}^{d-1}$, whence $\bar\gamma^{\mu, \mu} = (\mathrm{id} \times \mathrm{id})_\# \mu$ and $\mathcal{D}_p(\mu, \mu) = 0$.
- **Note**:
  - In dimension $d \ge 2$, when $\mu$ has two distinct atoms $x \ne x'$ and $\theta \in S_\mu$ is an overlap direction satisfying $\theta \cdot x = \theta \cdot x'$, the lifted plan $\gamma_\theta^{\mu, \mu}$ defined in Eq. (9) (`ExpST.tex` lines 280–281, with weights on lines 273–278) splits mass proportionally across the fiber $\bar x^\theta$, assigning positive off-diagonal mass
    $$\gamma_\theta^{\mu, \mu}(\{(x, x')\}) = \frac{\mu(\{x\})\,\mu(\{x'\})}{P(\bar x^\theta)} > 0,$$
    so $\gamma_\theta^{\mu, \mu} \ne (\mathrm{id} \times \mathrm{id})_\# \mu$ for $\theta \in S_\mu$ (whereas for $d = 1$, $\mathbb{S}^0 = \{-1, 1\}$ has $S_\mu = \emptyset$ and $\mathrm{supp}(\sigma) = \mathbb{S}^0$ already implies $\sigma \ll \mathcal{U}(\mathbb{S}^0)$).
  - Consequently, for $d \ge 2$, if $\sigma \in \mathcal{P}(\mathbb{S}^{d-1})$ satisfies $\mathrm{supp}(\sigma) = \mathbb{S}^{d-1}$ while assigning positive atom mass to an overlap direction $\theta_0 \in S_\mu$, then $\bar\gamma^{\mu, \mu}(\{(x, x')\}) \ge \sigma(\{\theta_0\}) \, \gamma_{\theta_0}^{\mu, \mu}(\{(x, x')\}) > 0$ and $\mathcal{D}_p(\mu, \mu) > 0$, so self-indiscernibility $\mathcal{D}_p(\mu, \mu) = 0$ fails.
  - Concretely, in dimension $d = 2$ with $p = 2$, taking $\theta_0 = (1, 0) \in \mathbb{S}^1$, $\sigma = \frac{1}{2}\mathcal{U}(\mathbb{S}^1) + \frac{1}{2}\delta_{\theta_0}$, and $\mu = \frac{1}{2}\delta_{(0, 0)} + \frac{1}{2}\delta_{(0, 1)}$, one has $\sigma \in \mathcal{P}(\mathbb{S}^1)$ with $\mathrm{supp}(\sigma) = \mathbb{S}^1$ and $\mu$ a two-atom finite discrete probability measure, yet $\gamma_{\theta_0}^{\mu, \mu} = \mu \otimes \mu \ne (\mathrm{id} \times \mathrm{id})_\# \mu$ and $\mathcal{D}_2(\mu, \mu) > 0$.
- **Lean counterexample**:
  - `Papers.arxiv_2410_12176.exists_full_support_slicingMeasure_estDist_self_pos` in [`MetricDiscrete.lean`](Papers/arxiv_2410_12176/MetricDiscrete.lean).
- **Amended statement formalized**:
  - Consistent with Appendix A.2 (`ExpST.tex` line 761, $\sigma = \mathcal{U}(\mathbb{S}^{d-1})$) and the absolute-continuity hypothesis $\sigma \ll \mathcal{U}(\mathbb{S}^{d-1})$ explicitly adopted by the authors in Appendix A.5 and Appendix B (`ExpST.tex` lines 1038, 1178, and 1231), `liftedPlan_self_of_notMem_overlapSet` proves $\gamma_\theta^{\mu, \mu} = (\mathrm{id} \times \mathrm{id})_\# \mu$ for all $\theta \in \mathbb{S}^{d-1} \setminus S_\mu$, `estDist_self_of_absolutelyContinuous` proves $\mathcal{D}_p(\mu, \mu) = 0$ whenever $\sigma \ll \mathcal{U}(\mathbb{S}^{d-1})$ (since $\sigma(S_\mu) = 0$ by `measure_overlapSet_eq_zero`), and `finiteDiscreteMetricSpace` (together with `finiteDiscreteUniformMetricSpace` for $\mathcal{U}(\mathbb{S}^{d-1})$ and `finiteDiscreteTempMetricSpace` for $\sigma_\tau$) establishes Theorem 2.10 / Theorem A.12 for all $d \ge 1$, $1 \le p < \infty$, and $\sigma \in \mathcal{P}(\mathbb{S}^{d-1})$ satisfying $\sigma \ll \mathcal{U}(\mathbb{S}^{d-1})$.

### 2. Exponent Hypothesis $1 \le p < \infty$ in Theorem 2.10 and Theorem A.12

- **Compiled source location (`arXiv:2410.12176v2`)**:
  - Section 2.3, Theorem 2.10 (`ExpST.tex` lines 372–375) and Appendix A.4, Theorem A.12 (`ExpST.tex` lines 930–944).
- **Note**:
  - In `ExpST.tex` line 373, the hypothesis `%Let $c(x,y)=\|x-y\|^p$, for $1\leq p<\infty$.` is commented out, leaving the compiled statements of Theorem 2.10 and Theorem A.12 without an explicit lower bound on $p$. The triangle inequality for $\mathcal{D}_p$ relies on the $L^p$ Minkowski inequality and fails for $0 < p < 1$ (e.g., at $p = 1/2$).
- **Amended statement formalized**:
  - `estDist_triangle`, `finiteDiscreteMetricSpace`, `finiteDiscreteUniformMetricSpace`, and `finiteDiscreteTempMetricSpace` in [`MetricDiscrete.lean`](Papers/arxiv_2410_12176/MetricDiscrete.lean) restore the hypothesis `1 ≤ p` (matching the intended range $1 \le p < \infty$ in `ExpST.tex` line 373 and Remark 2.9).

### 3. Ambient Space Typo ($\Omega \subset \mathbb{R}$ vs. $\Omega \subset \mathbb{R}^d$) in Lemmas B.1 and B.2

- **Compiled source location (`arXiv:2410.12176v2`)**:
  - Appendix B, Lemmas B.1 and B.2.
- **Note**:
  - The statements of Lemmas B.1 and B.2 write $\Omega \subset \mathbb{R}$, whereas the ambient space of the measures $\mu^1, \mu^2, \mu_n^1, \mu_n^2$ is $\mathbb{R}^d$ (as in Theorem B.4 and Corollary B.5, where $\Omega \subset \mathbb{R}^d$ is compact).
- **Formalization**:
  - `tendsto_thetaSliceProb_of_tendsto` (Lemma B.1) and `tendsto_oneDimOptProbPlan_of_tendsto` (Lemma B.2) in [`WeakConvergence.lean`](Papers/arxiv_2410_12176/WeakConvergence.lean) are stated for probability measures on `EuclideanVec d` ($\mathbb{R}^d$), with compact $\Omega \subset \mathbb{R}^d$ in Lemma B.2 (and without requiring compact support in Lemma B.1).

## Source & Attribution

- **Title**: *Expected Sliced Transport Plans*
- **Author(s)**: Xinran Liu, Rocío Díaz Martín, Yikun Bai, Ashkan Shahbazi, Matthew Thorpe, Akram Aldroubi, Soheil Kolouri
- **Copyright**: Copyright © 2024 Xinran Liu, Rocío Díaz Martín, Yikun Bai, Ashkan Shahbazi, Matthew Thorpe, Akram Aldroubi, Soheil Kolouri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.12176 (`arXiv:2410.12176v2`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized version**: `arXiv:2410.12176v2` (`ExpST.tex`).
- **Scope**: Formalizes all mathematical definitions, remarks, lemmas, propositions, theorems, and corollaries across Section 2 (Sections 2.1–2.3), Section 3 (temperature slicing in Section 3.2, plan interpolation in Section 3.3, weak* equivalence in Section 3.4, and LOT barycentric projection/embedding in Section 3.5), Appendix A (Sections A.1–A.5), and Appendix B, including both panels of Figure 1 (`Lifting_Experiment.pdf` / Remark A.1). Empirical benchmark evaluations in Section 3 (visual comparisons, Point Cloud MNIST 2D interpolations, logistic regression accuracies, and t-SNE plots) are numerical experiments rather than formal theorems.
- **Slicing-measure hypothesis in Definition 2.6 and Theorem 2.10**: As documented in `## Formalization Notes`, in dimension $d \ge 2$, self-indiscernibility $\mathcal{D}_p(\mu, \mu) = 0$ requires nullity of the finite atom-overlap locus $\sigma(S_\mu) = 0$, which holds for every probability measure $\sigma \ll \mathcal{U}(\mathbb{S}^{d-1})$ (including $\mathcal{U}(\mathbb{S}^{d-1})$ and the Gibbs temperature slicing measures $\sigma_\tau$ of Section 3.2), whereas topological full support $\mathrm{supp}(\sigma) = \mathbb{S}^{d-1}$ alone admits counterexamples (`exists_full_support_slicingMeasure_estDist_self_pos`).

## Canonical Carriers & Shared Foundations

All definitions and theorems are stated directly on shared upstream carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Ambient Euclidean geometry & unit sphere**: `EuclideanSpace ℝ (Fin d)` (`EuclideanVec d`), `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` (`UnitSphere d`), and uniform surface probability measure `TauCeti.Probability.uniformSphereMeasure`.
- **Optimal transport & Wasserstein geometry**: `TauCeti.IsCoupling`, `TauCeti.IsOptimalCoupling`, `TauCeti.transportCost`, `TauCeti.wassersteinEDist`, `TauCeti.HasFiniteMoment`, stability of optimal plans (`TauCeti.exists_isOptimalCoupling_tendsto_of_polishSpace`), and moment-convergence criteria (`TauCeti.tendsto_wassersteinEDist_of_tendsto_probabilityMeasure_of_tendsto_lintegral`).
- **1D monotone transport & uniqueness**: `MeasureTheory.Measure.quantileCoupling` (`TauCeti`) together with strict-convexity and $L^p$ ($1 < p < \infty$) uniqueness of 1D optimal transport plans in `PaperLib.MeasureTheory.OptimalTransport.OneDimUniqueness` (`MeasureTheory.Measure.existsUnique_isOptimalCoupling_edist_rpow`, `eq_quantileCoupling_of_isChain`).
- **Discrete probability laws, sorting, total variation & weak\* topology**: `MeasureTheory.IsWeightVec`, `MeasureTheory.IsDiscreteCoupling`, `MeasureTheory.finiteProbMeasure`, and `MeasureTheory.uniformProbMeasure` (`PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling`), `Tuple.sort` (`Mathlib.Data.Fin.Tuple.Sort`), `MeasureTheory.tvDist` (`Mathlib.MeasureTheory.Measure.TotalVariation.Defs`), and `MeasureTheory.ProbabilityMeasure` (`Mathlib.MeasureTheory.Measure.ProbabilityMeasure`).

## Module Structure & Source Mapping

All paper declarations reside inside `namespace Papers.arxiv_2410_12176` and are re-exported by [`Papers/arxiv_2410_12176.lean`](Papers/arxiv_2410_12176/):

| Module | Paper Sections | Principal Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2410_12176/Defs.lean) | Sec. 2.1 (Eq. (2)), Sec. 2.2.2 (Remark 2.1) | `sliceProj`, `thetaSlice`, `oneDimOptPlan`, `existsUnique_isOptimalCoupling_thetaSlice`, `IsDiscreteProbMeasure`, `IsFiniteDiscreteProbMeasure`, `thetaFiber`, `quotientThetaEquiv`, `fiberMass`, `IsDiscreteProbMeasure.fiberMass_eq_zero_iff` |
| [`LiftedPlan.lean`](Papers/arxiv_2410_12176/LiftedPlan.lean) | Sec. 2.2.2 (Eq. (9), Lemma 2.3), App. A.5 (Lemma A.13, Remark A.14) | `liftedWeight`, `liftedPlan`, `isCoupling_liftedPlan`, `map_sliceProj_prod_liftedPlan`, `overlapSet`, `measure_overlapSet_eq_zero`, `measurable_liftedWeight`, `ae_liftedWeight_eq_oneDimOptPlan` |
| [`ExpectedPlan.lean`](Papers/arxiv_2410_12176/ExpectedPlan.lean) | Sec. 2.3 (Defs. 2.4 & 2.6, Remarks 2.5, 2.7, 2.8, Eqs. (10)–(12)), Sec. 3.2 (Eq. (14)), App. A.1 (Lemma A.5), App. A.2 (Prop. A.6) | `estWeight`, `estPlan`, `isCoupling_estPlan`, `sliceEstEDist`, `sliceEstDist`, `estEDist`, `estDist`, `estDist_rpow_eq_integral_sliceEstDist`, `wassersteinDist_le_estDist`, `tempSlicingMeasure`, `isProbabilityMeasure_tempSlicingMeasure`, `absolutelyContinuous_tempSlicingMeasure`, `tendsto_wassersteinEDist_of_isCompact`, `exists_subseq_tendsto_isOptimalCoupling_of_isCompact` |
| [`UniformSorting.lean`](Papers/arxiv_2410_12176/UniformSorting.lean) | Sec. 2.2.1 (Eqs. (3)–(8)), Remark 2.9 (Eq. (13)), App. A.1 (Remark A.1 / Fig. 1), Secs. 3.2–3.5 (Eqs. (15)–(16)) | `sortPerm`, `measurableSet_sortPerm_eq`, `uniformWeightMatrix`, `isDiscreteCoupling_uniformWeightMatrix`, `oneDimOptPlan_uniformProbMeasure`, `oneDimOptPlan_uniformProbMeasure_eq_sum_uniformWeightMatrix`, `liftedPlan_uniformProbMeasure_of_notMem_overlapSet`, `liftedPlan_uniformProbMeasure_eq_sum_uniformWeightMatrix`, `estDist_rpow_uniformProbMeasure_eq`, `figure1a_sorting_and_liftedPlan`, `figure1b_overlapping_thetaSlice`, `figure1b_oneDimOptPlan`, `figure1b_liftedPlan`, `discreteTempWeights`, `planInterpolation`, `barycentricProjection`, `lotEmbedding`, `sum_smul_barycentricProjection` |
| [`RationalMetric.lean`](Papers/arxiv_2410_12176/RationalMetric.lean) | App. A.1 (Remark A.2, Eq. (17)), App. A.3 (Prop. A.7) | `estDist_self_of_absolutelyContinuous`, `estDist_eq_zero_iff`, `IsRationalDiscreteProbMeasure`, `exists_common_uniformProbMeasure_triple`, `sortChamber`, `estDist_rpow_uniformProbMeasure_eq_sum_sortChamber`, `estDist_triangle_uniformProbMeasure`, `estDist_triangle_of_isRationalDiscreteProbMeasure`, `rationalDiscreteMetricSpace` |
| [`MetricDiscrete.lean`](Papers/arxiv_2410_12176/MetricDiscrete.lean) | Sec. 2.3 (Thm. 2.10), App. A.4 (Lemmas A.8–A.11, Eqs. (20)–(23), Thm. A.12), Formalization notes counterexample | `tvDist_eq_sum_abs_of_measure_compl_eq_zero`, `exists_rational_weight_tvDist_tendsto`, `tendsto_tvDist_oneDimOptPlan`, `tendsto_tvDist_liftedPlan`, `tendsto_tvDist_estPlan`, `abs_estDist_rpow_sub_le_max_mul_tvDist`, `tendsto_estDist_of_same_support`, `estDist_triangle`, `FiniteDiscreteProbMeasure`, `finiteDiscreteMetricSpace`, `finiteDiscreteUniformMetricSpace`, `finiteDiscreteTempMetricSpace`, `exists_irrational_finiteDiscreteProbMeasure_metric_witness`, `exists_full_support_slicingMeasure_estDist_self_pos` |
| [`WeakConvergence.lean`](Papers/arxiv_2410_12176/WeakConvergence.lean) | Sec. 3.4, App. B (Lemmas B.1–B.3, Thm. B.4, Cor. B.5) | `tendsto_thetaSliceProb_of_tendsto`, `tendsto_oneDimOptProbPlan_of_tendsto`, `liftedCouplingSet`, `exists_subseq_tendsto_liftedProbPlan_mem_liftedCouplingSet`, `uniqueLiftSet`, `compl_uniqueLiftSet_subset_overlapSet_union`, `measure_uniqueLiftSet_eq_one`, `ae_tendsto_sliceEstDist_of_tendsto`, `tendsto_estDist_of_tendsto_weakStar`, `tendsto_estDist_zero_iff_tendsto_weakStar`, `tendsto_countableGeomTruncProb_and_estDist_zero` |
