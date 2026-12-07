# Spherical Two-Distance Sets and Graph Eigenvalues

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jiang Zhou, *Spherical two-distance sets and graph eigenvalues*.

## Formalization Notes

Formalized source: Jiang Zhou, *Spherical two-distance sets and graph eigenvalues*, `arXiv:2402.11787` (compiled LaTeX source through `\end{document}`).

None.

## Source & Attribution

- **Title**: *Spherical two-distance sets and graph eigenvalues*
- **Author(s)**: Jiang Zhou
- **Copyright**: Copyright © 2025 Jiang Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.11787 (`arXiv:2402.11787v3`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All formalizable results across Sections 2–5 of the compiled preprint (`arXiv:2402.11787`, ending at `\end{document}`, excluding `%`-commented draft remarks in the TeX source) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via the umbrella module [`Papers.arxiv_2402_11787`](Papers/arxiv_2402_11787/). Several spectral correspondence and bound theorems are proved without redundant scalar bounds (`-1 ≤ β` is omitted in `theorem_3_1_*`, `theorem_3_2`, `corollary_3_3*`, `theorem_3_4`, `theorem_3_5`, `proposition_4_1_*`, `theorem_4_2_*`, `maxSphericalCodeSize_eq_max_spectral`, `theorem_5_3`, and `theorem_5_4`, and `α < 1` is also omitted in `theorem_3_1_forward*` and `theorem_3_2`, while `-1 ≤ β` is retained in `theorem_5_1`'s parameter set and `theorem_5_2`).

## Module Overview

| Section | Topic | Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| §2 | Spectral preliminaries, smallest-eigenvalue bound, rank-one inertia updates | `Preliminaries.lean` | `eigenvalueCodimension`, `lemma_2_1`, `lemma_2_4_case1`–`4`, `lemma_2_5_case1`–`4` |
| §3–4 | Spherical codes, Gram matrix, code rank, `N_{α,β}(d)`, `α`/`β`-graphs | `SphericalCodes.lean` | `IsSphericalTwoDistanceSet`, `IsSphericalCode`, `maxSphericalCodeSize`, `alphaGraph`, `betaGraph` |
| §3 | Correspondence and bounds for associated `α`-graphs | `AlphaGraph.lean` | `theorem_3_1_forward`/`_converse`, `theorem_3_2`, `corollary_3_3`, `theorem_3_4`, `theorem_3_5` |
| §4 | Correspondence and remarks for associated `β`-graphs | `BetaGraph.lean` | `proposition_4_1_forward`/`_converse`, `theorem_4_2_forward`/`_converse`, `remark_2_*` |
| §5 (setup) | Block-diagonal Drazin calculus, disjoint unions, `𝒢_{μ,r}`, `N(r,p,μ)`, `N*(r,p,μ)` | `BoundsSetup.lean` | `IsInSpectralFamily`, `maxSpectralSize`, `maxSpectralSizeEq`, `disjointReplicatePlusComplete` |
| §5 | Extremal bounds on spherical two-distance sets | `Bounds.lean` | `theorem_5_1`, `maxSphericalCodeSize_eq_max_spectral`, `localStructureBound`, `theorem_5_2`, `theorem_5_3`, `theorem_5_4` |
