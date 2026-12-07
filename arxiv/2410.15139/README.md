# Formalization of `arXiv:2410.15139v1` (*The discrete charm of iterated function systems*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below refer to the compiled LaTeX source `main.tex` (`arXiv:2410.15139v1`).

### 1. Remark 4.1: parameter range $\lambda > 1$ for dilation roundoffs

- **Location**: Section 4, Remark 4.1 (`\label{rem_m_nonabsor}`, `main.tex` line 223, `arXiv:2410.15139v1`).
- **Source statement**: For $C = \mathcal{D}^n(\delta)$ and the $\delta$-roundoff $\tilde{w}$ of $w(x) = \lambda x$ with $\lambda > 1$, the remark states that $\mathcal{M} = \{\mathbf{0}\}$ because $\mathbf{0}$ is the only periodic point of $\tilde{w}$.
- **Note**: Under Definition 4.2, the $\delta$-cubes $C_\delta(m)$ of Definition 4.1 (`\eqref{delta_cube}`) use half-open intervals $[(m_i - 1/2)\delta, (m_i + 1/2)\delta)$. Whenever $1 < \lambda \le 3/2$ (and $n > 0$, $\delta > 0$), the nonzero lattice point $x = \delta(-1, \dots, -1)$ satisfies $w(x)_i = -\lambda \delta \in [(-3/2)\delta, (-1/2)\delta)$, so $w(x) \in C_\delta(-1, \dots, -1)$ and $\tilde{w}(x) = x$. Thus $x \in \mathcal{M}$ and $\mathcal{M} \neq \{\mathbf{0}\}$. (At $\lambda = 3/2$, the positive point $\delta(1,\dots,1)$ rounds to $\delta(2,\dots,2)$ whereas $\delta(-1,\dots,-1)$ remains fixed.)
- **Formalized counterexample**: `Papers.arxiv_2410_15139.counterexample_rem_m_nonabsor_le_three_halves` in [`GridAndAbsorbing.lean`](Papers/arxiv_2410_15139/GridAndAbsorbing.lean) proves $x \neq 0$, $x \in \mathcal{M}$, and $\mathcal{M} \neq \{0\}$ for every dimension $n > 0$, step $\delta > 0$, and $1 < \lambda \le 3/2$.
- **Formalized statement**: `Papers.arxiv_2410_15139.periodicCore_dilation_gt_three_halves` in [`GridAndAbsorbing.lean`](Papers/arxiv_2410_15139/GridAndAbsorbing.lean) proves the intended properties ($\mathcal{M} = \{0\}$, $\{0\}$ is not an absorbing set, and there exist infinitely many pairwise distinct unbounded absorbing sets containing $0$) under the sharp condition $\lambda > 3/2$.

### 2. Proof of Theorem 4.7: neighborhood radius $r_0 + \varepsilon/2$

- **Location**: Section 4, proof of Theorem 4.7 (`\label{thm_alpha_eps}`, `main.tex` line 307, `arXiv:2410.15139v1`).
- **Source statement**: Setting $\Lambda^C(x_f, r_0) = \mathcal{D}^n(\delta) \setminus \Lambda(x_f, r_0)$ and $\varepsilon = \min\{d(\tilde{y}, x_f) : \tilde{y} \in \Lambda^C(x_f, r_0)\} > r_0$, the proof writes that $\Lambda(x_f, r_0 + \varepsilon/2)$ contains no point of $\Lambda^C(x_f, r_0)$ and therefore equals $\Lambda(x_f, r_0)$ (citing countability of $\Lambda^C(x_f, r_0)$ for existence of the minimum).
- **Note**: Whenever $r_0 \ge \varepsilon/2$ (i.e., $r_0 < \varepsilon \le 2 r_0$), we have $r_0 + \varepsilon/2 \ge \varepsilon$, so the ball of radius $r_0 + \varepsilon/2$ contains any lattice point in $\Lambda^C(x_f, r_0)$ realizing the minimum distance $\varepsilon$. In addition, countability alone does not ensure that a subset of $\mathbb{R}$ attains its infimum; existence of the minimum here follows from finiteness of bounded lattice intersections $\overline{B}(x_f, r_0 + 1) \cap \mathcal{D}^n(\delta)$.
- **Formalized counterexample**: `Papers.arxiv_2410_15139.counterexample_thm_alpha_eps_proof_radius` in [`GridAndAbsorbing.lean`](Papers/arxiv_2410_15139/GridAndAbsorbing.lean) constructs an explicit counterexample on $\mathbb{R}$ (`Module.Basis.singleton (Fin 1) ℝ`) with $\delta = 1$ and $w(x) = \frac{2}{3}x$ ($r = 2/3$, $x_f = 0$, $r_0 = 3/2$): the minimum distance on $\Lambda^C(0, 3/2)$ is $\varepsilon = 2 > r_0$, yet $\Lambda(0, r_0 + \varepsilon/2) = \Lambda(0, 5/2) \neq \Lambda(0, 3/2)$ (as $2 \in \Lambda(0, 5/2)$), while the midpoint radius $r_0 + (\varepsilon - r_0)/2 = (r_0 + \varepsilon)/2 = 7/4$ gives $\Lambda(0, r_0 + (\varepsilon - r_0)/2) = \Lambda(0, 3/2)$.
- **Formalized statement**: Theorem 4.7 itself is true and is proved using the corrected gap radius $r_0 + (\varepsilon - r_0)/2$ (bounded by $\min((d_{\min} - r_0)/2, 1/2)$) in `Papers.arxiv_2410_15139.isAbsorbingSet_closedBall_inter_lattice` in [`GridAndAbsorbing.lean`](Papers/arxiv_2410_15139/GridAndAbsorbing.lean).

## Source & Attribution

- **Title**: *The discrete charm of iterated function systems. A computer scientist's perspective on approximation of IFS invariant sets and measures*
- **Author(s)**: Tomasz Martyn
- **Copyright**: Copyright © 2024 Tomasz Martyn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.15139 (`arXiv:2410.15139v1`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source Version**: `arXiv:2410.15139v1` (`main.tex`).
- **Namespace**: All declarations are isolated inside `namespace Papers.arxiv_2410_15139` and exported via `Papers/arxiv_2410_15139.lean`.
- **Coverage**: All mathematical definitions, lemmas, propositions, theorems, corollaries, and formal remarks in Sections 4, 5, and 6 of `arXiv:2410.15139v1` are formalized. (Sections 1–3 consist of introductory motivation, literature review, and notation setup, and Section 7 states open problems.)
- **Formalization notes**: Two local discrepancies in Section 4 (`main.tex` lines 223 and 307) are recorded with Lean counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section & Results (`arXiv:2410.15139v1`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Sec. 4: Defs. 4.1–4.4, Thms. 4.1–4.2, Rem. 4.1, Cor. 4.3, Thms. 4.4–4.5, Lem. 4.6, Thm. 4.7, Cor. 4.8 | [`GridAndAbsorbing.lean`](Papers/arxiv_2410_15139/GridAndAbsorbing.lean) | `gridPoint`, `discretizationLattice`, `gridCube`, `halfCubeDiam`, `roundoff`, `roundoffMap`, `IsAbsorbingSet`, `periodicCore`, `HasMinimalAbsorbingSet`, `minimalAbsorbingComponents`, `componentBasin`, `periodicCore_dilation_gt_three_halves`, `dist_iterate_roundoffMap_le`, `isAbsorbingSet_closedBall_inter_lattice`, `hasMinimalAbsorbingSet_contraction` |
| Sec. 5.1–5.2: Lems. 5.1–5.2, Thms. 5.3–5.4, Cor. 5.5, Thm. 5.6, Cor. 5.7 | [`EuclideanContractivity.lean`](Papers/arxiv_2410_15139/EuclideanContractivity.lean) | `euclidBasis`, `coordSubspace`, `mem_coordSubspace_of_dist_lt`, `dist_ge_of_mem_gridCube_coordSubspace`, `periodicCore_roundoffMap_eq_singleton_of_lt_half`, `roundoffMap_translateMap`, `periodicCore_translateMap`, `roundoffMap_scaleMap`, `periodicCore_scaleMap` |
| Sec. 5.3: Lem. 5.8, Thm. 5.9 | [`RandomAffineContractions.lean`](Papers/arxiv_2410_15139/RandomAffineContractions.lean) | `affineContraction`, `cardMAS`, `compCountMAS`, `measurable_cardMAS_of_lt_one`, `measurable_compCountMAS_of_lt_one`, `map_cardMAS_eq_map_cond`, `map_compCountMAS_eq_map_cond`, `map_cardMAS_uniform_eq`, `map_compCountMAS_uniform_eq`, `exists_nonvacuous_sampling_thm` |
| Sec. 6.1–6.3: Defs. 6.1–6.2, Thms. 6.1–6.2, Lem. 6.3, Thm. 6.4, Cors. 6.5–6.6 (RIA) | [`DiscreteIFS.lean`](Papers/arxiv_2410_15139/DiscreteIFS.lean) | `DIFS`, `DIFS.kernel`, `ReachesPos`, `CommunicatesPos`, `IsPosIrreducible`, `IsPosCommunicatingClass`, `DIFS.isClosedSet_iff_setHutchinsonOp_subset`, `DIFS.setHutchinsonOp_eq_of_mem_recurrentClasses`, `DIFS.mem_minimalAbsorbingComponents_subset_of_inter_basin_nonempty`, `DIFS.ncard_recurrentClasses_le`, `DIFS.existsUnique_invariant_probability_of_unique_posRecurrentClass`, `DIFS.ae_tail_orbit_eq_recurrentClass`, `DIFS.ae_tendsto_visitCount_div_of_posRecurrentClass`, `DIFS.ae_tendsto_occupationProbMeasure_of_posRecurrentClass`, `DIFS.hasLaw_indexSampler_ria` |
| Sec. 6.2–6.3: Rems. 6.1–6.2, Cor. 6.5(c) (Eq. (6.5)) | [`DiscreteIFSRemarks.lean`](Papers/arxiv_2410_15139/DiscreteIFSRemarks.lean) | `singleton_difs_recurrentClasses_eq_minimalAbsorbingComponents`, `multiAttractorOneMapDIFS`, `multiAttractorOneMapDIFS_multiple_attractors`, `swapDIFS`, `swapDIFS_period`, `swapDIFS_unique_invariant_prob`, `swapDIFS_not_attractive`, `swapDIFS_ergodic_shift`, `swapDIFS_ergodic_birkhoff`, `difs_invariant_probability_eq_sum`, `difs_sum_invariant_probability` |
| Sec. 6.4 (Sets): Thm. 6.7, Rem. 6.3, Cor. 6.8, Lem. 6.9, Thm. 6.10, Cor. 6.11 | [`HyperbolicApprox.lean`](Papers/arxiv_2410_15139/HyperbolicApprox.lean) | `difs_contraction_ball`, `ifs_mapsTo_ball_and_attractor_subset`, `coro_difs_contr`, `existsUnique_invariant_probability_of_singleton_component`, `dist_orbit_roundoff_le`, `hausdorffDist_posRecurrentClass_attractor_le`, `dist_posRecurrentClassCompact_attractor_le`, `forall_pos_exists_delta_hausdorffDist_lt`, `tendsto_hausdorffDist_posRecurrentClass_attractor_zero` |
| Sec. 6.4 (Measures): Thm. 6.12 | [`InvariantMeasureApprox.lean`](Papers/arxiv_2410_15139/InvariantMeasureApprox.lean) | `ifsMarkovOp`, `IsIFSInvariantMeasure`, `ifsCodingMap`, `ifsInvariantMeasure`, `tendsto_iterate_ifsMarkovOp`, `existsUnique_isIFSInvariantMeasure`, `tendsto_tsum_stationary_measure_integral`, `tendsto_probMeasure_stationary_of_difs`, `exists_nonvacuous_weak_conv_euclid2` |
