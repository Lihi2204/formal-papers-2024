# Existence and Approximation of Fixed Points of Enriched Contractions in Quasi-Banach Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vasile Berinde, *"Existence and approximation of fixed points of enriched contractions in quasi-Banach spaces"*, `arXiv:2404.05754v1`.

## Formalization Notes

The notes below record statement discrepancies and minor formalization conventions identified in the compiled LaTeX source (`main.tex`) of Vasile Berinde, *"Existence and approximation of fixed points of enriched contractions in quasi-Banach spaces"*, `arXiv:2404.05754v1` (submitted 2024-04-05). Each mathematical discrepancy is backed by a compiling Lean 4 counterexample on genuine carriers in [`Papers/arxiv_2404_05754/Counterexamples.lean`](Papers/arxiv_2404_05754/Counterexamples.lean) and a sharp amended theorem in the main formalization modules.

---

### 1. Weight in the Series Completeness Characterization (Theorem 1, `main.tex:209-217`)

- **Source location**: Section 2 (`Preliminaries`), Theorem 1 (`main.tex:209-217`), citing Theorem 1.1 of Maligranda (2004).
- **Note**: The theorem statement asserts that a quasi-normed space $(X, \|\cdot\|)$ with quasi-triangle constant $C \ge 1$ is complete (a quasi-Banach space) if and only if every series satisfying $\sum_{n=1}^\infty \|x_n\| < \infty$ converges in $X$ with $\|\sum_{n=1}^\infty x_n\| \le \sum_{n=1}^\infty C^{n+1} \|x_n\|$. When $C > 1$, unweighted summability $\sum_{n=1}^\infty \|x_n\| < \infty$ is insufficient for convergence of $\sum_{n=1}^\infty x_n$; in fact, the proof in `main.tex:229` assumes the weighted summability hypothesis $\sum_{n=1}^\infty C^n \|x_n\| < \infty$.
- **Lean 4 counterexample**: In Tychonoff's $2$-quasi-Banach sequence space $\ell_{1/2}$ (`EllHalfSeq`, with `isQuasiNorm_ellHalfSeq` and `isQuasiComplete_ellHalfSeq` in [`Preliminaries.lean`](Papers/arxiv_2404_05754/Preliminaries.lean)), the sequence $x_n = (n + 1)^{-2} e_n$ (`harmonicInvSqSeq`) satisfies $\sum_{n=0}^\infty \|x_n\| = \sum_{n=0}^\infty (n + 1)^{-2} < \infty$ (`summable_norm_harmonicInvSqSeq`), yet its partial sums do not converge in $\ell_{1/2}$ (`not_exists_quasiTendsto_sum_harmonicInvSqSeq` in [`Counterexamples.lean`](Papers/arxiv_2404_05754/Counterexamples.lean)) because $\sum_{k=0}^\infty \sqrt{|s_k|} = \sum_{k=0}^\infty (k + 1)^{-1} = \infty$.
- **Amended formalization**: `isQuasiComplete_iff_summable_series` in [`Preliminaries.lean`](Papers/arxiv_2404_05754/Preliminaries.lean) proves the equivalence under the exponentially weighted summability hypothesis `Summable (fun n ↦ C ^ (n + 1) * ‖x n‖)` (indexed from $n = 0$), yielding $\|\sum_{n=0}^\infty x_n\| \le \sum_{n=0}^\infty C^{n+2} \|x_n\|$.

---

### 2. Invariant Domain in Example 1 (`main.tex:391`)

- **Source location**: Section 3, Example 1 (`main.tex:391`).
- **Note**: Example 1 defines $E = [\frac{1}{2}, 2]^2 \subset \mathbb{R}^2$ and considers $T : E \to E$ given by $T(x, y) = (1 - x, 1 - y)$ for all $(x, y) \in E$. However, $T$ does not map $[\frac{1}{2}, 2]^2$ into itself (for example, $T(2, 2) = (-1, -1) \notin [\frac{1}{2}, 2]^2$; the symmetric invariant square around the fixed point $(\frac{1}{2}, \frac{1}{2})$ is $[0, 1]^2$, or $[-1, 2]^2$).
- **Lean 4 counterexample**: `not_mapsTo_example1_box_reflectionPlane` in [`Counterexamples.lean`](Papers/arxiv_2404_05754/Counterexamples.lean) proves `¬ Set.MapsTo reflectionPlane (Set.Icc (1 / 2) 2 ×ˢ Set.Icc (1 / 2) 2) (Set.Icc (1 / 2) 2 ×ˢ Set.Icc (1 / 2) 2)`.
- **Amended formalization**: In [`Examples.lean`](Papers/arxiv_2404_05754/Examples.lean), `reflectionPlane` is analyzed on all of $\mathbb{R}^2$ (where `isEnrichedContraction_reflectionPlane` proves the $(b, 1-b)$-enriched contraction inequality for all $u, v \in \mathbb{R}^2$ and all $b \in (0, 1)$, and `fixedPoints_reflectionPlane` establishes $\operatorname{Fix}(T) = \{(\frac{1}{2}, \frac{1}{2})\}$), and `mapsTo_unitSquare_reflectionPlane` verifies invariance on $[0, 1]^2$.

---

### 3. Picard vs. Krasnoselskij Iteration in Theorem 7 (`main.tex:502-514`)

- **Source location**: Section 4, Theorem 7 (`main.tex:502-514`, proof `main.tex:516-522`).
- **Note**: Theorem 7 states that under hypotheses (i)–(iv) on two norms (quasi-norms) $\|\cdot\|_d$ and $\|\cdot\|_\rho$, *"Then $T$ is a Picard operator"* (meaning that the Picard iterates $T^n x_0$ converge to the unique fixed point $x^*$ for every $x_0 \in X$). When $b > 0$, $T$ need not be a Picard operator; as the proof itself (`main.tex:517-521`) shows, it is the averaged mapping $T_\lambda x = (1 - \lambda) x + \lambda T x$ with $\lambda = \frac{1}{b + 1}$ that is a Picard operator (equivalently, the Krasnoselskij iterates $T_\lambda^n x_0$ converge to $x^*$). Only when $b = 0$ (so $\lambda = 1$ and $T_1 = T$) is $T$ itself necessarily a Picard operator.
- **Lean 4 counterexample**: On $\mathbb{R}$ equipped with the standard norm $\|\cdot\|_d = \|\cdot\|_\rho = |\cdot|$, the map $T(x) = 1 - x$ is a $(\frac{1}{2}, \frac{1}{2})$-enriched contraction satisfying all hypotheses (i)–(iv) of Theorem 7 with unique fixed point $\frac{1}{2}$, yet `not_isPicardOperator_one_sub` in [`Counterexamples.lean`](Papers/arxiv_2404_05754/Counterexamples.lean) proves `¬ IsPicardOperator (fun x : ℝ ↦ 1 - x)` because the Picard iterates $T^n(0)$ alternate between $0$ and $1$, whereas `IsPicardOperator (averagedMap (2 / 3) (fun x : ℝ ↦ 1 - x))` holds.
- **Amended formalization**: `maia_quasiBanach_enriched_contraction`, `maia_quasiBanach_enriched_contraction_averaged`, and `maia_quasiBanach_enriched_contraction_norm` in [`AsymptoticAndMaia.lean`](Papers/arxiv_2404_05754/AsymptoticAndMaia.lean) establish (in the general setting of two quasi-norms) that $\operatorname{Fix}(T) = \{p\}$, that $T_\lambda$ with $\lambda = \frac{1}{b + 1} \in (0, 1]$ is a quasi-Picard operator (so the Krasnoselskij iterates $T_\lambda^n x_0$ converge to $p$ for all $x_0 \in X$), and that $T$ itself is a quasi-Picard operator when $b = 0$.

---

### 4. Index Convention in Corollary 3 (iii) (`main.tex:429-430`)

- **Source location**: Section 3, Corollary 3 (iii) (`main.tex:429-430`).
- **Note**: In `banach_enriched_contraction_principle` ([`EnrichedContractions.lean`](Papers/arxiv_2404_05754/EnrichedContractions.lean)), the error bound $\|x_{n+i-1} - p\| \le \frac{c^i}{1 - c} \|x_n - x_{n-1}\|$ is stated with `1 ≤ n` (rather than $n = 0, 1, 2, \dots$) so that `n - 1` is well-defined without `ℕ`-subtraction truncation.

## Source & Attribution

- **Title**: *Existence and approximation of fixed points of enriched contractions in quasi-Banach spaces*
- **Author(s)**: Vasile Berinde
- **Copyright**: Copyright © 2024 Vasile Berinde (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.05754 (`arXiv:2404.05754v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2404.05754v1` (`main.tex`).
- **Scope**: Complete formalization of every compiled definition, lemma, proposition, theorem, corollary, and concrete example in Sections 2–4 (plus the continuity remark in Section 5 item 3), using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations live inside `namespace Papers.arxiv_2404_05754` and are built directly on canonical quasi-norm (`NormedSpace.IsQuasiNorm`, `NormedSpace.IsQuasiNormedSpace`, `NormedSpace.IsQuasiComplete`, `NormedSpace.IsQuasiContractingWith`), quasimetric (`CoifmanWeiss.IsQuasiMetric`), and Maia fixed-point (`IsMaiaContraction`) definitions from `PaperLib`.
- **Source statement notes**: Three statement discrepancies in `arXiv:2404.05754v1` (the exponential weight $C^n$ in Maligranda's series completeness criterion, the self-mapping domain of Example 1, and Krasnoselskij vs. Picard iteration in Theorem 7) are documented in `## Formalization Notes`, accompanied by compiling counterexamples in [`Counterexamples.lean`](Papers/arxiv_2404_05754/Counterexamples.lean) and sharp amended theorems in the main modules.

## Module Overview

| Module | Source Reference | Key Declarations (`Papers.arxiv_2404_05754`) |
| --- | --- | --- |
| [`Preliminaries.lean`](Papers/arxiv_2404_05754/Preliminaries.lean) | Section 2: Definitions 1–2, Equation (1), $\ell_{1/2}$ (Equation (2)), Theorem 1 (Maligranda's completeness theorem, `main.tex:209-259`), Lemma 1 (Equation (4)) | `quasiNormDist`, `isQuasiMetric_quasiNormDist`, `EllHalfSeq`, `isQuasiNorm_ellHalfSeq`, `isQuasiComplete_ellHalfSeq`, `isQuasiComplete_iff_summable_series`, `isQuasiCauchy_of_step_ratio_le` |
| [`EnrichedContractions.lean`](Papers/arxiv_2404_05754/EnrichedContractions.lean) | Section 3: Definition 3 (Equation (5)), Remarks 3.1–3.2, $T_\lambda$ (Equation (6)), Theorem 2 (Equation (7)), Corollary 3 (Equations (12)–(13)) | `IsEnrichedContractionWith`, `IsEnrichedContraction`, `IsEnrichedContractionWith.continuous`, `averagedMap`, `fixedPoints_averagedMap_eq`, `krasnoselskijIter`, `IsEnrichedContractionWith.isQuasiContractingWith_averagedMap`, `enriched_contraction_principle`, `banach_enriched_contraction_principle` |
| [`Examples.lean`](Papers/arxiv_2404_05754/Examples.lean) | Sections 3–4: Example 1, Example 2 | `maligrandaNorm`, `isQuasiNormFun_maligrandaNorm`, `not_isQuasiNormFun_one_maligrandaNorm`, `reflectionPlane`, `isEnrichedContraction_reflectionPlane`, `fixedPoints_reflectionPlane`, `rusStepMap`, `not_continuous_rusStepMap`, `contractingWith_rusStepMap_iterate_two` |
| [`AsymptoticAndMaia.lean`](Papers/arxiv_2404_05754/AsymptoticAndMaia.lean) | Section 4: Theorem 4, Theorem 5, Picard operators (`main.tex:478-485`), Theorem 6, Theorem 7 | `existsUnique_isFixedPt_of_contractingWith_iterate`, `iterate_enriched_contraction_principle`, `IsPicardOperator`, `IsQuasiPicardOperator`, `maia_two_metric_picard`, `maia_quasiBanach_enriched_contraction`, `maia_quasiBanach_enriched_contraction_norm` |
| [`Counterexamples.lean`](Papers/arxiv_2404_05754/Counterexamples.lean) | Statement discrepancy witnesses for Theorem 1 (`main.tex:209-217`), Example 1 (`main.tex:391`), and Theorem 7 (`main.tex:502-514`) | `harmonicInvSqSeq`, `not_exists_quasiTendsto_sum_harmonicInvSqSeq`, `not_mapsTo_example1_box_reflectionPlane`, `not_isPicardOperator_one_sub` |
