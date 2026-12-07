# Assouad Type Dimensions of Homogeneous Moran Sets and Cantor-Like Sets

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Assouad type dimensions of homogeneous Moran sets and Cantor-like sets* by
Yanzhe Li, Jun Li, Shuang Liang, and Manli Lou (`arXiv:2407.14837v2`, submitted 2024-07-20). Every
declaration in `Papers/arxiv_2407_14837/` is verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero additional axioms or unproven hypotheses.

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing
`main.tex` (`arXiv:2407.14837v2`, submitted 2024-07-20).

### 1. Positive-Diameter Hypothesis in Lemma 1, Equation (4.2)

- **Source location**: `main.tex`, lines 371–384 (`arXiv:2407.14837v2`), citing Chen (2019, `\cite{C19}`).
- **Source statement**: For any compact subset $F$ of a metric space $(X, d)$, Equation states
  $$\dim_{\mathrm{L}} F = \sup\left\{s \ge 0 : \exists\, b, c > 0 \text{ such that } \forall\, 0 < r < b,\; \forall\, r < R < |F|,\; \forall\, x \in F,\; N_r(B(x, R) \cap F) \ge c (R / r)^s\right\},$$
  where $|F| = \mathrm{diam}(F)$.
- **Note**: When $F$ is a singleton compact set (for example $F = \{0\} \subset \mathbb{R}$), $|F| = \mathrm{diam}(\{0\}) = 0$, so the strict scale range $0 < r < R < |F|$ is empty. Every $s \ge 0$ then satisfies the inner universal quantification vacuously (e.g. with $b = c = 1$), making the supremum on the right-hand side equal to $\infty$ (`⊤ : ℝ≥0∞`), whereas $\dim_{\mathrm{L}}(\{0\}) = 0$ under Equation (1.2) (`\label{Assouad2}`, `main.tex:180-184`, which uses an unconstrained positive scale cutoff $0 < r < R < b$, matching `Metric.lowerDim` and Fraser 2021, `\cite{Fra21}`, Section 3.1). Note that Equation for $\dim_{\mathrm{A}}(F)$ holds unconditionally for all compact sets $F$ (including singletons and $\emptyset$) because the infimum over all $s \ge 0$ evaluates to $0$.
- **Formalization resolution**:
  - `Papers.arxiv_2407_14837.lowerDim_eq_iSup_diamCutoff_of_diam_pos` and `Papers.arxiv_2407_14837.lowerDim_eq_iSup_diamCutoff_of_isCompact` include the natural non-degeneracy hypothesis `0 < Metric.diam F` (equivalently `F.Nontrivial` on a metric space).
  - `Papers.arxiv_2407_14837.iSup_diamCutoff_singleton_eq_top` and `Papers.arxiv_2407_14837.not_lowerDim_eq_iSup_diamCutoff_singleton` provide a machine-checked counterexample on the compact set `{(0 : ℝ)}` in `ℝ`.
  - Downstream results (Theorem 2) are completely unaffected because every homogeneous Moran set $E \in \mathcal{M}(I, \{n_k\}, \{c_k\})$ is compact with strictly positive diameter (`HomogeneousMoranStructure.diam_limitSet_pos`).

### 2. Minor Typographical Notes Resolved Silently in Signatures

- **Proposition 3 (`\label{pro3}`, `main.tex:563`)**: The prose writes $E \in \mathcal{C}(J, \{n_k\}, \{c_k\}, \{a_k\})$ (transposing the parameter order relative to $\mathcal{C}(J, \{c_k\}, \{n_k\}, \{a_k\})$ in Definition 2, `main.tex:299`, and Theorems 3–4) and then writes "$F$ satisfies" in place of "$E$ satisfies". `Papers.arxiv_2407_14837.proposition3_cantorLike` uses the canonical Definition 2 predicate `IsCantorLikeSet J c n a E` consistently for $E$.
- **Perturbation sequence nonnegativity (`\label{CL}`, `main.tex:283-299` vs. Remarks 3 & 5, `main.tex:308-310`, `362-364`)**: Definition 2 introduces $\{a_k\}_{k \ge 1}$ as "a sequence of positive real numbers" with $\sum_{k=1}^\infty a_k < +\infty$, whereas Remarks 3 and 5 explicitly specialize $\mathcal{C}(I, \{c_k\}, \{n_k\}, \{a_k\})$ to $a_k = 0$ for all $k \ge 1$. `CantorLikeStructure` therefore requires `0 ≤ a k` (`a_nonneg`) together with summability `Summable (fun k ↦ a (k + 1))`, accommodating both strictly positive summable perturbations and the $a_k = 0$ homogeneous Moran case seamlessly.

## Source & Attribution

- **Title**: *Assouad type dimensions of homogeneous Moran sets and Cantor-like sets*
- **Author(s)**: Yanzhe Li, Jun Li, Shuang Liang, Manli Lou
- **Copyright**: Copyright © 2024 Yanzhe Li, Jun Li, Shuang Liang, Manli Lou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.14837 (`arXiv:2407.14837v2`); arXiv math.GN (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Structure

All definitions and theorems are stated on shared metric and measure-theoretic carriers:
`Metric.assouadDim`, `Metric.lowerDim`, `Metric.assouadSpectrum`, `Metric.lowerSpectrum`,
`Metric.coveringNumber`, `EuclideanSpace ℝ (Fin d)`, and `MeasureTheory.Measure` (including
Lebesgue Haar volume and countable product probability measures `MeasureTheory.Measure.infinitePi`).

General metric-space and measure-theoretic infrastructure used by the formalization is developed in:

- `PaperLib.Topology.MetricSpace.AssouadSpectrum.ScaleCutoff`: internal-covering, open-ball,
  scale-cutoff, and diameter-cutoff equivalences for `Metric.assouadDim`, `Metric.lowerDim`, and
  `Metric.assouadSpectrum` on pseudometric spaces without requiring ambient doubling.
- `PaperLib.Topology.MetricSpace.AssouadSpectrum.ScaleFunction`: ball-mass homogeneity
  (`MeasureTheory.IsBallMassHomogeneousOn`), two-sided geometric ball-doubling ratios
  (`MeasureTheory.IsBallDoublingRatioOn`), bounded logarithmic scale functions
  (`MeasureTheory.IsScaleFunctionOn`), and the resulting `Filter.limsup` and `Filter.liminf`
  representations of `Metric.assouadSpectrum` and `Metric.lowerSpectrum`.

The paper-specific modules inside `namespace Papers.arxiv_2407_14837` are organized as follows:

1. **`Papers/arxiv_2407_14837/MoranStructures.lean`** (Section 2):
   - Finite word spaces `Word n k`, prefix/concatenation operations, cumulative counts
     `wordCount n k` ($N_k = \prod_{i=1}^k n_i$), and cumulative contraction products
     `scaleProd c k` ($\delta_k = \prod_{i=1}^k c_i$).
   - Homogeneous Moran structures `HomogeneousMoranStructure` and sets `IsHomogeneousMoranSet`
     ($\mathcal{M}(I, \{n_k\}, \{c_k\})$), affine rescaling `rescaleToUnit` to $[0, 1]$,
     compactness `isCompact_limitSet`, nonemptiness `limitSet_nonempty`, positive diameter
     `diam_limitSet_pos`, and bounded branching `bddAbove_n_of_inf_c_pos` when $\inf_{k \ge 1} c_k > 0$.
   - Geometric similarity `IsGeometricallySimilar` in `EuclideanSpace ℝ (Fin d)`, Cantor-like
     structures `CantorLikeStructure` and sets `IsCantorLikeSet`
     ($\mathcal{C}(J, \{c_k\}, \{n_k\}, \{a_k\})$ with $a_k \ge 0$ and $\sum_{k=1}^\infty a_k < \infty$),
     the isometric embedding `isCantorLikeSet_of_isHomogeneousMoranSet` into $\mathbb{R}^1$ with
     $a_k = 0$ when $\inf_{k \ge 1} c_k > 0$, and concrete witnesses `middleThirdMoranStructure` in
     $\mathbb{R}$ and `planarFourCornerCantorLikeStructure` in $\mathbb{R}^2$.
2. **`Papers/arxiv_2407_14837/HomogeneousMoranDim.lean`** (Sections 3 & 4):
   - Diameter-cutoff characterizations `assouadDim_eq_iInf_diamCutoff_of_isCompact` and
     `lowerDim_eq_iSup_diamCutoff_of_diam_pos` (Lemma 1), together with the singleton
     counterexample `not_lowerDim_eq_iSup_diamCutoff_singleton` on `{(0 : ℝ)}` when
     $0 < \mathrm{diam}(F)$ is omitted (see `## Formalization Notes`).
   - Exact Assouad dimension formula `assouadDim_eq_of_isHomogeneousMoranSet` (Theorem 1),
     lower-dimension upper bound `lowerDim_le_of_isHomogeneousMoranSet` (Theorem 2), corollaries
     under $\inf_{k \ge 1} c_k > 0$ (Remark 4), and evaluation $\log 2 / \log 3$ on the middle-third
     Cantor set (`assouadDim_middleThirdMoranSet`, `lowerDim_le_middleThirdMoranSet`).
3. **`Papers/arxiv_2407_14837/CantorLikeMeasure.lean`** (Section 5):
   - Two-sided comparability between cumulative similarity ratios and $\delta_k$, Euclidean
     Lebesgue volume-packing proofs of $\sup_{k \ge 1} c_k < 1$ (`sup_c_lt_one`) and
     $\sup_{k \ge 1} n_k < \infty$ (`bddAbove_n`), and uniform ball-cell intersection bounds
     (`exists_card_cells_inter_ball_le`).
   - Infinite-product probability measure pushed forward to `CantorLikeStructure.cantorLikeMeasure`,
     two-sided ball-mass sandwich $\mu(B(x, r)) \asymp N_k^{-1}$ on $(\delta_k |J|, \delta_{k-1} |J|]$,
     and Proposition 3 (`proposition3_cantorLike`) establishing ball-mass homogeneity, geometric
     ball-doubling ratios, and the piecewise scale function $h(r) = \log N_k / (-\log \delta_k)$.
4. **`Papers/arxiv_2407_14837/CantorLikeSpectrum.lean`** (Sections 3 & 5):
   - Scale-function spectrum representations `proposition1_assouadSpectrum_scaleFunction` and
     `proposition2_lowerSpectrum_scaleFunction` (Propositions 1 & 2).
   - Discrete and continuous index functions `spectrumIndex` ($l(\theta, k)$), `spectrumIndexStar`
     ($l^*(\theta, r)$), and `spectrumIndexDoubleStar` ($l^{**}(\theta, r)$) together with their
     bracketing inequalities and uniform gap bounds (`exists_spectrumIndex_sub_le`,
     `exists_spectrumIndexDoubleStar_sub_star_le`).
   - Exact Assouad and lower spectrum formulas `assouadSpectrum_eq_of_isCantorLikeSet` (Theorem 3)
     and `lowerSpectrum_eq_of_isCantorLikeSet` (Theorem 4), isometric deduction for homogeneous
     Moran sets with $\inf_{k \ge 1} c_k > 0$ (Remark 5), and concrete evaluations on the
     middle-third Cantor set in $\mathbb{R}$ ($\log 2 / \log 3$) and the four-corner Cantor-like set
     in $\mathbb{R}^2$ ($\log 4 / \log 3$).

## Source Correspondence Summary

| Source item (`arXiv:2407.14837v2`) | Primary Lean declaration(s) (`Papers.arxiv_2407_14837`) |
|:--- |:--- |
| Definition 1 (`\label{hps}`, `main.tex:233-255`) | `HomogeneousMoranStructure`, `IsHomogeneousMoranSet` |
| Remark 1 (`main.tex:256-258`) | `HomogeneousMoranStructure.rescaleToUnit`, `assouadDim_limitSet_rescaleToUnit`, `lowerDim_limitSet_rescaleToUnit` |
| Definition 2 (`\label{CL}`, `main.tex:283-299`) | `IsGeometricallySimilar`, `CantorLikeStructure`, `IsCantorLikeSet` |
| Remarks 3 & 5 (`main.tex:308-310`, `362-364`) | `isCantorLikeSet_of_isHomogeneousMoranSet`, `assouadSpectrum_eq_of_isHomogeneousMoranSet_of_inf_c_pos`, `lowerSpectrum_eq_of_isHomogeneousMoranSet_of_inf_c_pos` |
| Theorem 1 (`\label{thm1}`, `main.tex:320-326`) | `assouadDim_eq_of_isHomogeneousMoranSet` |
| Remark 4 (`main.tex:328-331`) | `HomogeneousMoranStructure.bddAbove_n_of_inf_c_pos`, `assouadDim_eq_of_isHomogeneousMoranSet_of_inf_c_pos` |
| Theorem 2 (`\label{thm2}`, `main.tex:334-340`) | `lowerDim_le_of_isHomogeneousMoranSet` |
| Theorem 3 (`\label{thm3}`, `main.tex:343-350`) | `assouadSpectrum_eq_of_isCantorLikeSet` |
| Theorem 4 (`\label{thm4}`, `main.tex:353-360`) | `lowerSpectrum_eq_of_isCantorLikeSet` |
| Lemma 1 (`\label{eq}`, `main.tex:371-384`) | `assouadDim_eq_iInf_diamCutoff_of_isCompact`, `lowerDim_eq_iSup_diamCutoff_of_diam_pos`, `not_lowerDim_eq_iSup_diamCutoff_singleton` |
| Proposition 1 (`\label{pro1}`, `main.tex:545-552`) | `proposition1_assouadSpectrum_scaleFunction` |
| Proposition 2 (`\label{pro2}`, `main.tex:553-558`) | `proposition2_lowerSpectrum_scaleFunction` |
| Proposition 3 (`\label{pro3}`, `main.tex:562-569`) | `proposition3_cantorLike` |
