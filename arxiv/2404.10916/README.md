# On the Li--Zheng theorem (`arXiv:2404.10916v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gennadiy Feldman's *"On the Li--Zheng theorem"* (`arXiv:2404.10916v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *On the Li--Zheng theorem*
- **Author(s)**: Gennadiy Feldman
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2404.10916 (`arXiv:2404.10916v1`, formalized version `arXiv:2404.10916v1`); arXiv math.PR (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Covers all formalizable results of Sections 1–4 in `main.tex` (`arXiv:2404.10916v1`), stated over canonical carriers (`ℝ`, `ℚ_[p]`, `ZMod p`, `TauCeti.ForcedDiscrete ℚ`, `PontryaginDual`, `MeasureTheory.lcaCharFun`, and `TopologicalAddGroup.IsCompactElement`). The two open problems and the brief closing remark citing external results for arbitrary $\mathbf{a}$-adic solenoids up to Gaussian convolution at the end of Section 4 are non-claim discussion outside the proved theorem inventory.

## Module Structure

### Paper Formalization (`namespace Papers.arxiv_2404_10916`)

* [`Papers/arxiv_2404_10916.lean`](Papers/arxiv_2404_10916/) — root export re-exporting all modules below.
* [`Papers/arxiv_2404_10916/RealVariables.lean`](Papers/arxiv_2404_10916/RealVariables.lean) — Section 1 and Section 2 (real-valued random variables: polynomial classification, moment-free and finite-moment Li--Zheng theorems, coefficient equivalence, and Poisson boundary counterexample).
* [`Papers/arxiv_2404_10916/LCAFunctionalEquation.lean`](Papers/arxiv_2404_10916/LCAFunctionalEquation.lean) — Section 3 compact-element lemma and shared LCA harmonic-analysis functional-equation machinery (`dualMul`, `lcaCharFun_linearForms_eq`, `lca_linearForms_of_det_ne`, `lca_linearForms_of_det_eq`, `exists_compactSubgroup_signFlip_counterexample`).
* [`Papers/arxiv_2404_10916/PadicVariables.lean`](Papers/arxiv_2404_10916/PadicVariables.lean) — Section 3 ($p$-adic random variables on `ℚ_[p]`: Li--Zheng theorem, outer-marginal uniqueness, and sharpness counterexample via `ℤ_[p] ↪ ℚ_[p]`).
* [`Papers/arxiv_2404_10916/FiniteFieldAndRational.lean`](Papers/arxiv_2404_10916/FiniteFieldAndRational.lean) — Section 4 (finite field `ZMod p` for `p ≠ 2`, discrete rational field `TauCeti.ForcedDiscrete ℚ`, and rational Poisson boundary counterexample).

### Shared Supporting Infrastructure

* [`PaperLib/Analysis/FunctionalEquation/LinearFormPolynomial.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/FunctionalEquation/LinearFormPolynomial.lean) — bivariate shift-difference calculus and polynomial classification for continuous solutions of linear-form functional equations on `ℝ`.
* [`PaperLib/Topology/Algebra/Group/CompactElement.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/Algebra/Group/CompactElement.lean) — compact elements, constancy of continuous group polynomials, `MeasureTheory.lcaCharFun` uniqueness/translation characterization on Polish LCA groups, and trigonometric-series probability measures on compact abelian groups.

## Source-to-Lean Correspondence

| Compiled TeX Item (`main.tex`, `arXiv:2404.10916v1`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1, Lemma `\label{le1}` (L134–144) | `lemma_1_1` | `RealVariables.lean` |
| Section 1, Li--Zheng theorem (`\begin{A}`, L152–164) | `theorem_A_li_zheng` | `RealVariables.lean` |
| Section 2, Theorem `\label{th1}` (L192–407) | `theorem_2_1` | `RealVariables.lean` |
| Section 2, Theorem `\label{th3}` (L409–441) | `real_coeff_conditions_iff`, `theorem_2_2` | `RealVariables.lean` |
| Section 2, Remark `\label{re1}` (L443–535) | `remark_2_3_unique_marginals`, `remark_2_3_counterexample`, `remark_2_3_counterexample_exists` | `RealVariables.lean` |
| Section 3, Lemma `\label{le2}` (L558–561) | `lemma_3_1` | `LCAFunctionalEquation.lean` |
| Section 3, Theorem `\label{th2}` (L581–955) | `theorem_3_2` | `PadicVariables.lean` |
| Section 3, Corollary `\label{co1}` (L956–977) | `corollary_3_3` | `PadicVariables.lean` |
| Section 3, Proposition `\label{pr1}` (L982–1116) | `proposition_3_4` | `PadicVariables.lean` |
| Section 4, Theorem `\label{th4}` (L1153–1193) | `theorem_4_1` | `FiniteFieldAndRational.lean` |
| Section 4, Proposition `\label{pr2}` (L1196–1238) | `proposition_4_2` | `FiniteFieldAndRational.lean` |
| Section 4, Theorem `\label{th5}` (L1279–1326) | `theorem_4_3` | `FiniteFieldAndRational.lean` |
| Section 4, Remark `\label{re2}` (L1328–1337) | `remark_4_4_unique_marginals`, `remark_4_4_counterexample` | `FiniteFieldAndRational.lean` |
