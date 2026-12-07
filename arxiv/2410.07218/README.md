# Estimating Hausdorff Dimension via Box-Counting and Information Dimensions (`arXiv:2410.07218v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, theorems, and dynamical scaling analysis in:

> José Luis Ponte Bejarano, Juan Carlos Ponte Bejarano, Alexis Rodriguez Carranza, and Eddy Cristiam Mirando Ramos,
> *Estimación de la dimensión de Hausdorff por dimensión de conteo por cajas y dimensión de información*,
> `arXiv:2410.07218v1` (`math.GM`, 2024).

## Formalization Notes

The following minor discrepancies were noted while formalizing `Article_Dimension.tex` (`arXiv:2410.07218v1`):

### 1. Hypothesized condition for infinite lower-dimensional Hausdorff measure in Comentario 1(b)

- **Source location**: `Article_Dimension.tex`, Section 2.1, Comentario 1 (part b, line 158; `arXiv:2410.07218v1`).
- **Note**: For $t < s$, the text states that if $H^s(A) < \infty$, then $H^t(A) = \infty$ as $\delta \to 0$. When $H^s(A) = 0$, the condition $H^s(A) < \infty$ holds, yet $H^t(A)$ need not be infinite (for example, when $A$ is a singleton, $H^t(A) = 0$ for all $t > 0$). The sharp condition ensuring $H^t(A) = \infty$ for $t < s$ (as subsequently used in Definición 3) is $0 < H^s(A)$ (equivalently $H^s(A) \ne 0$).
- **Lean counterexample & amended statement** (`Papers/arxiv_2410_07218/HausdorffDim.lean`):
  - `Papers.arxiv_2410_07218.com1_part_b_counterexample` proves on $A = \{0\} \subset \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) with $s = 1$ and $t = 1/2$ that $t < s$ and $\mu H[1]\ \{0\} < \top$, while $\mu H[1/2]\ \{0\} \ne \top$.
  - `Papers.arxiv_2410_07218.hausdorffMeasure_eq_top_of_gt` proves the sharp statement: if $t < s$ and $0 < \mu H[s]\ A$, then $\mu H[t]\ A = \top$.

### 2. Numerical evaluation of the asymptotic box-counting limit in Section 4

- **Source location**: `Article_Dimension.tex`, Section 4, display equation on line 524 (`arXiv:2410.07218v1`).
- **Note**: Using the two-point scaling formula $n(2^{-b}) = 177 \cdot (5763 / 177)^{(b - 3)/4}$ from line 522, the text writes
  $$\lim_{b \to \infty} \frac{\log_2\bigl(177 \cdot (5763/177)^{(b-3)/4}\bigr)}{\log_2(2^b)} = 1.27.$$
  The exact value of this limit is $\frac{1}{4}\log_2(5763 / 177) = \frac{\log(5763 / 177)}{4 \log 2} \approx 1.25625$, which lies strictly in $(1.25, 1.26)$ and is therefore strictly less than $1.27$.
- **Lean proof & bounds** (`Papers/arxiv_2410_07218/HenonAttractor.lean`):
  - `Papers.arxiv_2410_07218.tendsto_henon_boxDim_estimate` proves convergence of the scaling ratio to $\frac{1}{4}\log_2(5763 / 177)$.
  - `Papers.arxiv_2410_07218.henon_asymptotic_limit_bounds` and `Papers.arxiv_2410_07218.henon_asymptotic_limit_ne_paper` prove $1.25 < \frac{1}{4}\log_2(5763 / 177) < 1.26$ and $\frac{1}{4}\log_2(5763 / 177) \ne 1.27$.

## Source & Attribution

- **Title**: *Estimación de la dimensión de Hausdorff por dimensión de conteo por cajas y dimensión de información*
- **Author(s)**: José Luis Ponte Bejarano, Juan Carlos Ponte Bejarano, Alexis Rodriguez Carranza, Eddy Cristiam Mirando Ramos
- **Copyright**: Copyright © 2024 José Luis Ponte Bejarano, Juan Carlos Ponte Bejarano, Alexis Rodriguez Carranza, Eddy Cristiam Mirando Ramos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.07218 (`arXiv:2410.07218v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized statements and proofs in `Papers.arxiv_2410_07218` are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical Euclidean spaces (`EuclideanSpace ℝ (Fin n)`), Hausdorff measures and dimensions (`MeasureTheory.Measure.hausdorffMeasure`, `MeasureTheory.dimH`), metric covering and packing numbers (`Metric.coveringNumber`, `Metric.packingNumber`, `Metric.diamCoveringNumber`, `Metric.upperBoxDim`, `Metric.lowerBoxDim`), and discrete Shannon entropy and Kullback–Leibler divergence (`InformationTheory.shannonEntropyReal`, `InformationTheory.klDiv`).

- Sections 2.1, 2.2, and 3 are formalized in full, including explicit counterexamples establishing sharpness of the hypotheses in Comentario 1(b), Theorem 2, and Theorem 3.
- In Section 4, the Hénon map, Hénon's 1976 convex trapping quadrilateral and forward-invariant compact attractor, the Table 1 box-counting dataset, and the exact asymptotic limit of the log-linear box-counting scaling formula are formalized; the empirical box counts $n(2^{-k})$ for $k \in \{3, 4, 5, 6, 7\}$ are recorded as the source dataset from the paper's grid-counting experiment rather than re-computed numerically from floating-point trajectories.

## Module Structure

| Source Section | Module | Main Declarations |
|:--- |:--- |:--- |
| Section 2.1 (Defs. 1–3, Comentario 1, Props. 1–2) | `Papers/arxiv_2410_07218/HausdorffDim.lean` | `IsDeltaCover`, `hausdorffPremeasure`, `hausdorffMeasure_eq_iSup_hausdorffPremeasure`, `hausdorffPremeasure_le_mul_hausdorffPremeasure`, `hausdorffMeasure_eq_zero_of_lt`, `hausdorffMeasure_eq_top_of_gt`, `dimH_eq_sInf_hausdorffMeasure_zero`, `dimH_eq_sSup_hausdorffMeasure_top`, `hausdorffMeasure_image_le_of_lipschitzWith`, `dimH_image_le_of_lipschitzWith`, `dimH_iUnion_nat` |
| Section 2.2 (Defs. 4–6, Comentario 2, Prop. 3, Thm. 1) | `Papers/arxiv_2410_07218/BoxDim.lean` | `epsNeighborhood`, `volume_epsNeighborhood_singleton_fin_three`, `unitBallVol`, `volumeBoxRatio`, `eUpperMinkowskiDim`, `eLowerMinkowskiDim`, `HasMinkowskiDim`, `HasBoxDim`, `volume_epsNeighborhood_le_coveringNumber_mul`, `packingNumber_mul_le_volume_epsNeighborhood`, `eUpperMinkowskiDim_eq_eUpperBoxDim`, `eLowerMinkowskiDim_eq_lowerBoxDim`, `hasMinkowskiDim_iff_hasBoxDim`, `hausdorffMeasure_le_rpow_of_hasDiamCover`, `dimH_le_lowerBoxDim_euclidean`, `dimH_le_upperBoxDim_euclidean`, `dimH_le_of_hasBoxDim` |
| Section 3 (Def. 7, Eq. (8), Thms. 2–3) | `Papers/arxiv_2410_07218/InformationDim.lean` | `shannonEntropyBase2`, `shannonEntropyBase2_eq_sum_logb`, `klDiv_uniform_nonneg`, `shannonEntropyBase2_le_logb_card`, `infoContent`, `empiricalCellMeasure`, `infoScaleRatio`, `eUpperInfoDim`, `eLowerInfoDim`, `HasInfoDim`, `eUpperInfoDim_le_eUpperBoxDim`, `eLowerInfoDim_le_lowerBoxDim`, `infoDim_le_boxDim`, `dimH_le_eLowerInfoDim`, `dimH_le_eUpperInfoDim`, `dimH_le_of_hasInfoDim` |
| Section 4 (Hénon attractor, Table 1) | `Papers/arxiv_2410_07218/HenonAttractor.lean` | `henonMap`, `henonA`, `henonB`, `henonClassical`, `henonTrappingQuad`, `mapsTo_henonClassical_henonTrappingQuad`, `henonPosFixedPt`, `henonAttractor`, `henonAttractor_invariant`, `henonAttractor_dimH_le_two`, `henonBoxCountData`, `henonScaledCount`, `tendsto_henon_boxDim_estimate`, `hasBoxDim_of_coveringNumber_eq_henonScaledCount`, `henon_asymptotic_limit_bounds` |
| Umbrella | `Papers/arxiv_2410_07218.lean` | Re-exports all four modules under `namespace Papers.arxiv_2410_07218` |
