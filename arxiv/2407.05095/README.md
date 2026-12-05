# Weighted Cone-Volume Measures of Pseudo-Cones (`arXiv:2407.05095`)

## Formalization Notes

1. **Lemma 7 (`main.tex` lines 389–409)**:
   - **Source statement**: Let $K_j \in ps(C)$ for $j \in \mathbb{N}_0$, and let $\omega \subset \Omega_{C^\circ}$ be nonempty and compact. Suppose that $t > 0$ satisfies $\nu_{K_0}^{-1}(\omega) \subset \operatorname{int} C^-(t)$ and $\emptyset \ne K_j \cap C^-(t) \to K_0 \cap C^-(t)$ as $j \to \infty$. Then the restriction $V_{K_j}^\Theta \llcorner \omega$ converges weakly to $V_{K_0}^\Theta \llcorner \omega$.
   - **Note**: Two boundary conditions are omitted in the stated hypotheses:
     1. *Portmanteau boundary-nullity condition $V_{K_0}^\Theta(\partial\omega) = 0$*: Weak convergence of global measures $\mu_j \xrightarrow{w} \mu_0$ (established in Lemma 6 for the truncated pseudo-cones $K_j^{(\varpi)}$) implies weak convergence of the restricted measures $\mu_j \llcorner \omega \xrightarrow{w} \mu_0 \llcorner \omega$ only when $\mu_0(\partial\omega) = 0$. When $\omega$ carries an atom of $V_{K_0}^\Theta$ on its relative boundary $\partial\omega$ (for instance $\omega = \{u_0\}$), approximating directions $u_j \to u_0$ with $u_j \ne u_0$ produce measures $V_{K_j}^\Theta$ whose mass concentrates at $u_j \notin \omega$, so $(V_{K_j}^\Theta \llcorner \omega)(\Omega_{C^\circ}) = 0 \not\to V_{K_0}^\Theta(\{u_0\}) > 0$.
     2. *Closure of support points $\bm{x}_{K_0}(\operatorname{cl}\omega) \subset \{y \in E : \langle y, \mathfrak{v} \rangle < t\}$*: In `main.tex` line 398, choosing a compact neighborhood $\varpi \subset \Omega_{C^\circ}$ with $\omega \subset \operatorname{int}\varpi$ and $\nu_{K_0}^{-1}(\varpi) \subset \operatorname{int} C^-(t)$ requires controlling all support points $\bm{x}_{K_0}(\operatorname{cl}\omega)$ rather than only the regular-boundary preimage $\nu_{K_0}^{-1}(\omega)$ (which can omit singular points on $\partial K_0$ where multiple outer normals occur).
   - **Impact on Section 5**: The main realization theorem (Theorem 2) is unaffected: in Section 5, the exhaustion thresholds $\tilde{r}_i \in (r_{i+1}, r_i)$ are chosen outside the countable set of values $r$ for which $(\varphi + V_K^\Theta)(L_r) > 0$, which directly guarantees $V_K^\Theta(\partial\tilde{\omega}_i) = 0$, while $\bm{x}_K(\tilde{\omega}_i) \subset \{y \in E : \langle y, \mathfrak{v} \rangle < t_m\}$ follows from Lemma 10.
   - **Lean counterexample**: `Papers.arxiv_2407_05095.not_tendsto_restrict_weightedConeVolumeMeasure_without_frontier_eq_zero_finTwo` in `Papers/arxiv-2407.05095/Witnesses.lean` constructs an explicit counterexample on `EuclideanSpace ℝ (Fin 2)` with $C = \mathbb{R}_{\ge 0}^2$ (`Convex.nonnegQuadrantFinTwo`), $\Theta(y) = \|y\|^{-3/2}$ (`stdWeightDensityFinTwo`, $q = 3/2$), $\omega = \{(-1/\sqrt{2}, -1/\sqrt{2})\}$, $K_0 = \operatorname{diagWulffFinTwo}$, and $K_j = \operatorname{coneWulffShape}(C, \{u_j\}, 1)$ with $u_j \to u_0$, $u_j \ne u_0$, satisfying every literal hypothesis of Lemma 7 in `main.tex` while failing weak convergence of $V_{K_j}^\Theta \llcorner \omega$.
   - **Sharp amended statement**: `Papers.arxiv_2407_05095.tendsto_restrict_weightedConeVolumeMeasure_of_frontier_eq_zero` in `Papers/arxiv-2407.05095/LocalWeakConvergence.lean` adds $V_{K_0}^\Theta(\partial\omega) = 0$ and $\bm{x}_{K_0}(\operatorname{cl}\omega) \subset \{y \in E : \langle y, \mathfrak{v} \rangle < t\}$, and proves $V_{K_j}^\Theta \llcorner \omega \xrightarrow{w} V_{K_0}^\Theta \llcorner \omega$ for any Borel set $\omega \subset \Omega_{C^\circ}$ with compact closure in $\Omega_{C^\circ}$.

## Source & Attribution

- **Title**: *Weighted cone-volume measures of pseudo-cones*
- **Author(s)**: Rolf Schneider
- **Copyright**: Copyright © 2024 Rolf Schneider (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.05095v1 (`arXiv:2407.05095v1`); arXiv math.MG (2024-07-06)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of Rolf Schneider's paper *Weighted cone-volume measures of pseudo-cones* (`arXiv:2407.05095`, `main.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero extra axioms.

All declarations live in `namespace Papers.arxiv_2407_05095` and are stated directly on canonical geometric and measure-theoretic types (`Convex.ProperCone`, `Convex.IsPseudoCone`, `Convex.IsCPseudoCone`, `Convex.IsCDetermined`, `Convex.TendstoPseudoCone`, `Convex.coneWulffShape`, `MeasureTheory.Measure`, `MeasureTheory.FiniteMeasure`, `InnerProductSpace.euclideanHausdorffMeasure`).

**Scope & boundary notes**:
- Every formalizable definition, lemma, proposition, and theorem in `main.tex` (Sections 1–5) is formalized and proved under standard Lean axioms.
- In Lemma 7 (`main.tex` lines 389–409), the sharp restriction weak convergence $V_{K_j}^\Theta \llcorner \omega \xrightarrow{w} V_{K_0}^\Theta \llcorner \omega$ requires the Portmanteau boundary-nullity condition $V_{K_0}^\Theta(\partial\omega) = 0$ (together with $\bm{x}_{K_0}(\operatorname{cl}\omega) \subset \{y \in E : \langle y, \mathfrak{v} \rangle < t\}$). See `## Formalization Notes` for details and a concrete counterexample on `EuclideanSpace ℝ (Fin 2)` when $V_{K_0}^\Theta(\partial\omega) > 0$.

## Module Structure & Source Correspondence

| Module | Source Section (`main.tex`) | Key Definitions & Theorems |
|:--- |:--- |:--- |
| `Papers/arxiv-2407.05095/Defs.lean` | Sections 1–2 | `IsWeightDensity`, `sphericalBoundaryDist` ($\Delta(\omega)$), `sin_sphericalBoundaryDist_le_neg_inner`, `coeDualSet`, `nuPreimage` ($\nu_K^{-1}(\omega)$), `coneStarSet` ($[0, K, \omega]$) |
| `Papers/arxiv-2407.05095/Measures.lean` | Sections 1–2 | `weightedSurfaceAreaMeasure` ($S_{n-1}^\Theta(K, \cdot)$), `weightedConeVolumeMeasure` ($V_K^\Theta$), `weightedCovolume` ($V^\Theta(K)$), `weightedConeVolumeMeasure_smul_pos`, `weightedConeVolumeMeasure_vadd_eq_zero` |
| `Papers/arxiv-2407.05095/NecessaryGrowth.lean` | Section 3 | `exists_hyperplane_cap_bound` (Lemma 1), `coneVolumeMeasure_le_div_sphericalBoundaryDist_pow` (Theorem 1) |
| `Papers/arxiv-2407.05095/WeightedProperties.lean` | Section 4 | `weightedSurfaceAreaMeasure_eq_map_omegaCone`, `weightedConeVolumeMeasure_eq_div_integral` (Lemma 4), `isFiniteMeasure_weightedSurfaceAreaMeasure` & `isFiniteMeasure_weightedConeVolumeMeasure` (Lemma 5) |
| `Papers/arxiv-2407.05095/WeakConvergence.lean` | Section 4 | `tendstoUniformlyOn_absPseudoSupportFun_of_cap`, `tendstoUniformlyOn_absPseudoSupportFun`, `radialGaussMapPC_mem_of_isCDetermined`, `weightedSurfaceAreaMeasure_compl_eq_zero_of_isCDetermined`, `tendsto_weightedSurfaceAreaMeasure_of_isCDetermined` (Lemma 2) |
| `Papers/arxiv-2407.05095/LocalWeakConvergence.lean` | Section 4 | `tendsto_weightedConeVolumeMeasure_of_isCDetermined` (Lemma 6), `tendsto_coneTrunc_of_cap`, `nuPreimage_coneTrunc_eq_of_subset_interior`, `tendsto_restrict_weightedConeVolumeMeasure_of_frontier_eq_zero` (amended Lemma 7) |
| `Papers/arxiv-2407.05095/Variational.lean` | Section 5 | `integrableOn_weightedRadial_omegaCone`, `weightedCovolume_eq_div_integral_omegaCone`, `weightedCovolume_pos`, `hasDerivAt_weightedCovolume_coneWulffShape` (Aleksandrov variational formula, Lemma 8) |
| `Papers/arxiv-2407.05095/Realization.lean` | Section 5 | `exists_isCDetermined_weightedConeVolumeMeasure_eq_of_isCompact_support` (Section 5, Step 1 variational realization for measures with compact support in $\Omega_{C^\circ}$) |
| `Papers/arxiv-2407.05095/MainTheorem.lean` | Sections 1 & 5 | `weightedConeVolumeMeasure_lt_of_pseudoConeDist_eq_one` (Lemma 9), `nuPreimage_subset_closedBall_div_sin` (Lemma 10), `exists_isCPseudoCone_weightedConeVolumeMeasure_eq_iff` (Theorem 2) |
| `Papers/arxiv-2407.05095/Witnesses.lean` | Sections 1, 4, 5 | `stdWeightDensityFinTwo`, `exists_isCPseudoCone_weightedConeVolumeMeasure_eq_finTwo_witness` (joint non-vacuity witness on $\mathbb{R}_{\ge 0}^2$), `not_tendsto_restrict_weightedConeVolumeMeasure_without_frontier_eq_zero_finTwo` (counterexample to Lemma 7 without $V_{K_0}^\Theta(\partial\omega) = 0$) |
| `Papers/arxiv-2407.05095.lean` | Full paper | Barrel module re-exporting all submodules |
