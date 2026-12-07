# Gromov–Hausdorff Distances Between Normed Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of I. N. Mikhailov, *"Gromov--Hausdorff distances between normed spaces"* (`arXiv:2407.01388v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Extended vs. real Gromov–Hausdorff distances**: Because unbounded metric spaces frequently lie at infinite Gromov–Hausdorff distance, the primary invariant is modeled as `ghEDist X Y : ℝ≥0∞` (with real projection `ghDist X Y : ℝ` accompanied by `ghEDist X Y ≠ ⊤` hypotheses). Both the positive-radius metric realization infimum (Definitions 2–3) and the correspondence distortion formula (Claim `\label{claim: distGHformula}`) are proved for `ghEDist` and `ghDist`.
- **Metric imbalance domain guards**: Consistent with Theorem `\label{theorem: first_ineq_normed}` (`main.tex` line 230) and the proof of Theorem `\label{theorem: nicequantity}` (`main.tex` line 253), `metricImbalance V m` quantifies over injective configurations `v : Fin m → V`. Results asserting finite real inequalities or divergence for `sepRadius V m` and `metricImbalance V m` include explicit `[Nontrivial V]` and `3 ≤ m` hypotheses so that the underlying real `sInf` and `sSup` sets are nonempty and bounded (`sSup_toEReal_metricImbalanceSet_real_lt`, `sSup_toEReal_metricImbalanceSet_punit_eq_top`). All headline rigidity theorems (`exists_pos_distRatioDev_ge_of_gt_equilateralDim`, `nonempty_isometryEquiv_of_ghEDist_lt_top_finiteDimensional`, `nonempty_isometryEquiv_of_ghEDist_lt_top`) hold unconditionally for arbitrary finite-dimensional real normed spaces, including dimension zero.

The notes below record verified statement discrepancies encountered while formalizing I. N. Mikhailov, *"Gromov--Hausdorff distances between normed spaces"* (`arXiv:2407.01388v1`, `arXiv:2407.01388v1`, submitted 2024-07-01).

### 1. Finite-Dimensionality Hypothesis in Example 1 (`main.tex`, Section 3, line 219)

- **Source location**: `main.tex`, Section 3 ("Finite-dimensional case"), line 219 (`arXiv:2407.01388v1`).
- **Source statement**:
  > *"Let us consider any two non-isometric normed spaces $X$ and $Y$. For example, two copies of $\mathbb{R}^2$ one with the euclidean norm and one with the $\max$-norm. Let us also consider any $\varepsilon_1$-network $\sigma_1$ in $X$ and any $\varepsilon_2$-network $\sigma_2$ in $Y$. Then it immediately follows from the proven theorem that $\mathrm{d}_{GH}(\sigma_1, \sigma_2) = \infty$."*
- **Note**: Theorem `\label{theorem: base-iso}` immediately preceding Example 1 assumes that both normed spaces are finite-dimensional, and Theorem `\label{theorem: general}` in Section 4 assumes that at least one of the two normed spaces is finite-dimensional. When both $X$ and $Y$ are infinite-dimensional real normed spaces, $X$ and $Y$ can fail to be isometric while still having $\mathrm{d}_{GH}(\sigma_1, \sigma_2) = 0 < \infty$: taking $Y = \ell^2(\mathbb{N})$ and $X \subsetneq Y$ to be the dense linear subspace of finitely supported sequences, $Y$ is complete whereas $X$ is incomplete (so $X$ and $Y$ are not isometric), yet $X$ is dense in $Y$ so $\mathrm{d}_{GH}(X, Y) = 0$.
- **Lean counterexample**: `Papers.arxiv_2407_01388.exists_nonisometric_normedSpaces_ghEDist_covers_eq_zero` in `Papers/arxiv_2407_01388/FiniteDimensional.lean`.
- **Amended statements**:
  - `Papers.arxiv_2407_01388.ghEDist_cover_eq_top_of_not_isometric_finiteDimensional` in `Papers/arxiv_2407_01388/FiniteDimensional.lean` (under finite-dimensionality of both spaces, following Theorem `\label{theorem: base-iso}`), together with the $\mathbb{Z}^2$ lattice specialization `Papers.arxiv_2407_01388.ghEDist_intLatticeEuclideanTwo_intLatticeSupTwo`.
  - `Papers.arxiv_2407_01388.ghEDist_cover_eq_top_of_not_isometryEquiv` in `Papers/arxiv_2407_01388/MetricImbalance.lean` (requiring finite-dimensionality of only one of the two spaces, following Theorem `\label{theorem: general}`).

## Source & Attribution

- **Title**: *Gromov-Hausdorff distances between normed spaces*
- **Author(s)**: I. N. Mikhailov
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2407.01388 (`arXiv:2407.01388v1`, `arXiv:2407.01388v1`, submitted 2024-07-01); arXiv math.MG (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, claims, lemmas, theorems, corollaries, and examples of `arXiv:2407.01388v1` (Sections 2–4, including the cited preliminary results of Soltan, Brass, Wobst, and Mankiewicz) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero imported megatheorems, and zero unproved hypotheses. All paper-specific declarations reside in `namespace Papers.arxiv_2407_01388`.

## Module Structure & Source Mapping

| Paper Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| §2 Main definitions and preliminary results (`main.tex` lines 115–183) | `Papers/arxiv_2407_01388/Preliminaries.lean` | Definitions 1–10 (`openNeighborhood`, `simpleDist`, `MetricRealization`, `ghEDist`, `ghDist`, `Hyperspace`, `IsEquilateral`, `equilateralDim`, `natEquilateralDim`, `sepRadius`); Claim `\label{claim: distGHformula}` (`two_mul_ghEDist_eq_iInf_edistortion`, `two_mul_ghDist_eq_sInf_distortion`); Theorem `\label{theorem: theorem1}` (`compactSpace_iff_compactSpace_hyperspace`); Theorem `\label{theorem: theorem2}` (`nonempty_isometryEquiv_of_ghEDist_eq_zero`); Soltan's Theorem `\label{theorem: Soltan}` (`equilateralDim_le_two_pow_finrank`); Brass's Theorem `\label{theorem: infEd}` (`exists_equilateral_finset_of_not_finiteDimensional`); Theorem `\label{theorem: theorem3}` (`surjective_of_isometry_compact`); Mankiewicz's Theorem `\label{theorem: theorem6}` (`nonempty_isometryEquiv_iff_closedUnitBall`) |
| §3 Finite-dimensional case (`main.tex` lines 184–220) | `Papers/arxiv_2407_01388/FiniteDimensional.lean` | Map distortion `mapDistortion`; Theorem `\label{theorem: base-lemma}` (`compactSpace_completion_and_isometry_of_tendsto_mapEDistortion`); Lemma `\label{lemma: lessthaninf}` (`ghEDist_eq_zero_of_lt_top`); Theorem `\label{theorem: base-iso}` (`nonempty_isometryEquiv_of_ghEDist_lt_top_finiteDimensional`); Example 1 (`ghEDist_cover_eq_top_of_not_isometric_finiteDimensional`, `ghEDist_intLatticeEuclideanTwo_intLatticeSupTwo`, and infinite-dimensional counterexample `exists_nonisometric_normedSpaces_ghEDist_covers_eq_zero`) |
| §4 Metric imbalance (`main.tex` lines 222–293) | `Papers/arxiv_2407_01388/MetricImbalance.lean` | Triple distance ratio deviation `distRatioDev`; Theorem `\label{theorem: first_ineq_normed}` (`exists_pos_distRatioDev_ge_of_gt_equilateralDim`); metric imbalance `metricImbalance`; Theorem `\label{theorem: nicequantity}` (`sepRadius_sub_one_le_metricImbalance_and_le_two_mul_sepRadius_add_one`, `metricImbalance_bounds`); Corollary `\label{theorem: bigsetsinfinitebehaviour}` (`tendsto_metricImbalance_atTop`); Theorem `\label{theorem: second_ineq}` (`ghEDist_lower_bound_of_equilateral_finset`); asymptotic limit remark (`tendsto_mul_metricImbalance_div_two_add`, `eventually_ghEDist_ge_quarter_diam`); Theorem `\label{theorem: general}` (`nonempty_isometryEquiv_of_ghEDist_lt_top`, `ghEDist_eq_top_of_not_isometryEquiv`, `ghEDist_lt_top_iff_nonempty_isometryEquiv`, `ghEDist_cover_eq_top_of_not_isometryEquiv`) |
| Top-level umbrella | `Papers/arxiv_2407_01388.lean` | Re-exports `Preliminaries`, `FiniteDimensional`, and `MetricImbalance` |
