# Fixed Points for Three-Point Generalized Orbital Triangular Contractions (`arXiv:2404.15682`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Fixed points for three point generalized orbital triangular contractions* by Cristina Maria Păcurar and Ovidiu Popescu (`arXiv:2404.15682`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Fixed points for three point generalized orbital triangular contractions*
- **Author(s)**: Cristina Maria Pacurar, Ovidiu Popescu
- **Copyright**: Copyright © 2024 Cristina Maria Pacurar, Ovidiu Popescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.15682 (`arXiv:2404.15682v1`); arXiv math.GN (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Scope**: Formalizes all definitions, remarks, fixed-point theorems, Picard orbit convergence arguments, and finite/interval separating examples across Sections 2–5 of `arXiv:2404.15682`.
- **Axioms**: Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
- **Standing Nonemptiness Hypothesis**: In Lean's metric-space hierarchy, `MetricSpace X` does not bundle nonemptiness of `X`, so fixed-point existence theorems carry `[Nonempty X]` explicitly, while orbit convergence and uniqueness lemmas (`tendsto_iterate_fixedPt`, `eq_of_isFixedPt`) are proved without `[Nonempty X]`.
- **Continuity Obstruction (Remark 3.5)**: The discontinuous map $T : [0, 1] \to [0, 1]$ ($T(x) = 0$ on $[0, 1)$, $T(1) = 1/4$) is proved to be a generalized orbital triangular contraction (`isGenOrbitalTriangular_unitIntervalJumpMap`), discontinuous at $1$ (`not_continuous_unitIntervalJumpMap`), and therefore neither a Banach contraction nor a Petrov triangle-perimeter contraction (which likewise excludes any continuous triangle-contraction class).

## Section-to-Module Mapping

| Source Section | Lean Module | Key Declarations (`Papers.arxiv_2404_15682`) |
|:--- |:--- |:--- |
| Section 2 (Preliminaries) | [`Preliminaries.lean`](Papers/arxiv_2404_15682/Preliminaries.lean) | `IsBanachContractionWith`, `IsBanachContraction`, `IsGeneralizedKannanWith`, `IsGeneralizedKannan`, `no_prime_period_two_iff`, `eventually_iterate_ne_and_ne_apply` |
| Section 3 (Generalized orbital triangular contractions) | [`OrbitalContraction.lean`](Papers/arxiv_2404_15682/OrbitalContraction.lean) | `IsGenOrbitalTriangularContractionWith`, `IsGenOrbitalTriangularContraction`, `IsStrictOrbitalTriangular`, `IsBanachContraction.isGenOrbitalTriangular`, `IsTrianglePerimeterContraction.isStrictOrbitalTriangular`, `IsGenOrbitalTriangularContraction.existsUnique_fixedPt`, `unitIntervalJumpMap`, `exists_discontinuous_genOrbitalTriangular`, `exists_genOrbitalTriangular_not_banach_not_perimeter` |
| Section 4 (Generalized orbital triangular Kannan contractions) | [`OrbitalKannan.lean`](Papers/arxiv_2404_15682/OrbitalKannan.lean) | `IsGenOrbitalKannanWith`, `IsGenOrbitalKannan`, `isKannanContraction_isGenOrbitalKannan`, `IsGenOrbitalKannan.exists_isFixedPt`, `FourPointKannanSpace`, `fourPointKannanMap`, `fixedPoints_fourPointKannanMap` |
| Section 5 (Generalized orbital triangular Chatterjea contractions) | [`OrbitalChatterjea.lean`](Papers/arxiv_2404_15682/OrbitalChatterjea.lean) | `IsGenOrbitalChatterjeaWith`, `IsGenOrbitalChatterjea`, `isChatterjeaContraction_isGenOrbitalChatterjea`, `IsGenOrbitalChatterjea.existsUnique_fixedPt`, `FourPointChatterjeaSpace`, `fourPointChatterjeaMap`, `fixedPoints_fourPointChatterjeaMap` |
| Umbrella Export | [`../arxiv-2404.15682.lean`](Papers/arxiv_2404_15682/) | Re-exports all four paper modules |
