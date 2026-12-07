# Kenmotsu Lie Groups (`arXiv:2407.16506`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohamed Boucetta, *"Kenmotsu Lie groups"*, proving the complete classification of connected, simply-connected Kenmotsu Lie groups and the Einstein / Ricci curvature identity $\mathrm{Ric} = -2nh$.

## Formalization Notes

Source verified: Mohamed Boucetta, *"Kenmotsu Lie groups"*, `arXiv:2407.16506` (`main.tex`, submitted 2024-07-23).

None.

## Source & Attribution

- **Title**: *Kenmotsu Lie groups* (arXiv metadata title: *Kenmotsu LIe groups*)
- **Author(s)**: Mohamed Boucetta
- **Copyright**: Copyright © 2024 Mohamed Boucetta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.16506 (`arXiv:2407.16506v1`); arXiv math.DG (2024, submitted 2024-07-23); local source `main.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, and proof in `main.tex` (Sections 1 and 2) is formalized and proved with zero `sorry`s, entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), without external axiomatized theorems or conjectured assumptions.

Supporting paper-independent results (Jacobson's theorem on Lie algebras with invertible derivations, Hano–Benson–Gordon theorem on nilpotent Kähler Lie algebras, and global Lie group integration into solvable semidirect products `E' ⋊_A ℝ`) are likewise proved unconditionally under standard Lean axioms in `PaperLib`.

## Module Overview

- `Papers/arxiv_2407_16506.lean` (`Papers.arxiv_2407_16506`): Root import module re-exporting the full formalization.
- `Papers/arxiv_2407_16506/Defs.lean`: Left-invariant Riemannian metrics (`IsLeftInvariantMetric`), left-invariant almost contact metric structures (`IsLeftInvariantAlmostContactMetric`), Kenmotsu Lie groups (`IsKenmotsuLieGroup`), algebraic Kenmotsu Lie algebras (`IsKenmotsuLieAlgebra`), equivalence between the manifold and algebraic Kenmotsu conditions (`isKenmotsuLieGroup_iff_isKenmotsuLieAlgebra`), and Kenmotsu Lie group isomorphisms (`IsKenmotsuLieGroupIso`, `isKenmotsuLieGroupIso_of_one`).
- `Papers/arxiv_2407_16506/KenmotsuAlgebra.lean`: Orthonormal normal form for complex-linear endomorphisms satisfying `D + D^t = -2 Id` (`lemma_complex_skew_normal_form`), fundamental structural identities (`prop_kenmotsu_algebra_identities`), the horizontal Kähler ideal `HorizontalIdeal` and invertible derivation `horizontalDeriv` (`prop_horizontal_kahler_and_derivation`, `isNilpotent_horizontalIdeal`, `isLieAbelian_horizontalIdeal`), classification basis (`exists_kenmotsu_basis`), and constant curvature `-1` / Ricci curvature `Ric = -2n g` (`metricCurvature_eq_of_isKenmotsuLieAlgebra`, `metricRicci_eq_neg_two_mul_finrank`).
- `Papers/arxiv_2407_16506/ModelGroup.lean`: Construction of the `(2n + 1)`-dimensional real-analytic simply connected model Lie group `KenmotsuModelGroup lam` on `ℝ × ℂⁿ`, Lie group isomorphism to `TauCeti.SemidirectProdR (modelDerivCLM lam)` (`modelToSemidirectDiffeomorph`), left-invariant frame and bracket formulas (`bracket_modelE0_modelEj`, `bracket_modelE0_modelFj`), metric `h₀ = dt² + e^{2t} can` (`modelMetric`, `modelMetric_inner_apply`), canonical left-invariant Kenmotsu structure (`modelAlmostContactMetric`, `isKenmotsuLieGroup_model`), and Einstein / Ricci verification (`ricciTensor_model`, `isEinstein_model`).
- `Papers/arxiv_2407_16506/MainTheorem.lean`: Odd-dimension theorem (`exists_finrank_eq_two_mul_add_one_of_isKenmotsuLieGroup`), manifold Ricci curvature (`kenmotsuLieGroup_ricciTensor_eq`) and Einstein property (`kenmotsuLieGroup_isEinstein`), global classification of connected, simply-connected Kenmotsu Lie groups (`exists_isKenmotsuLieGroupIso_model`, `main_theorem`), and a joint non-vacuity witness on a non-abelian `3`-dimensional model (`nonempty_witness_main_theorem`).
- Supporting shared modules in `PaperLib`:
  - `PaperLib/Algebra/Lie/InvertibleDerivation.lean`: Jacobson's theorem that a finite-dimensional Lie algebra over a characteristic-zero field admitting an invertible derivation is nilpotent.
  - `PaperLib/Geometry/MetricLieGroup/Kahler.lean`: Hano–Benson–Gordon theorem that a nilpotent Kähler metric Lie algebra is abelian, together with the complex-linear normal form for skew-shifted endomorphisms.
  - `PaperLib/Geometry/MetricLieGroup/SolvableIntegration.lean`: Global integration of Lie algebra homomorphisms from finite-dimensional simply connected Hausdorff Lie groups into solvable semidirect products `E' ⋊_A ℝ`.

## Source Correspondence

| Compiled source (`main.tex`) | Formalized declarations |
|:--- |:--- |
| Section 1, eqs. `(1)`–`(2)` | `IsLeftInvariantMetric`, `IsLeftInvariantAlmostContactMetric`, `IsKenmotsuLieGroup`, `IsKenmotsuLieGroupIso` |
| Section 1, Theorem 1.1 | `exists_isKenmotsuLieGroupIso_model`, `kenmotsuLieGroup_isEinstein`, `kenmotsuLieGroup_ricciTensor_eq`, `main_theorem` |
| Section 2, eqs. `\label{mult}`, `\label{bracket}` & model `(G_λ, h₀, φ₀, ξ₀)` | `KenmotsuModelGroup`, `modelMetric`, `modelAlmostContactMetric`, `isKenmotsuLieGroup_model`, `ricciTensor_model`, `isEinstein_model` |
| Section 2, Lemma `\label{le}` | `lemma_complex_skew_normal_form` |
| Section 2, eqs. `\label{Levi}`, `\label{kenmostubis}` | `IsKenmotsuLieAlgebra`, `isKenmotsuLieGroup_iff_isKenmotsuLieAlgebra` |
| Section 2, Proposition `\label{pr}` | `prop_kenmotsu_algebra_identities` and component lemmas in `IsKenmotsuLieAlgebra` |
| Section 2, horizontal ideal Proposition (lines 364–389) | `HorizontalIdeal`, `horizontalJ`, `horizontalDeriv`, `prop_horizontal_kahler_and_derivation` |
| Section 2, Jacobson & Benson–Gordon deductions & Ricci formula | `isNilpotent_horizontalIdeal`, `isLieAbelian_horizontalIdeal`, `exists_kenmotsu_basis`, `metricRicci_eq_neg_two_mul_finrank` |

## Building

```bash
lake build
```
