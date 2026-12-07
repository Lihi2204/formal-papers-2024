# Formalization of *The Gelfand--Naimark Theorem from a Categorical Perspective* (`arXiv:2409.15681`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *El Teorema de Gelfand Naimark desde una perspectiva Categ\'orica The Gelfand--Naimark Theorem from a Categorical Perspective*
- **Author(s)**: Sebastian Alvarez Avendaño, Breitner Ocampo, Pedro Rizzo
- **Copyright**: Copyright © 2024 Sebastian Alvarez Avendaño, Breitner Ocampo, Pedro Rizzo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.15681 (`arXiv:2409.15681v1`); arXiv math.CT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2409.15681` (dated 2024-09-23), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All paper-specific definitions, lemmas, theorems, and instances reside inside `namespace Papers.arxiv_2409_15681`, built on Mathlib's `CommCStarAlgebra`, `WeakDual.characterSpace`, `gelfandStarTransform`, `CompHaus`, and `MaximalSpectrum` APIs and TauCeti's quotient $C^*$-algebra theory. Standard tacit standing hypotheses—notably `[Nontrivial A]` in the nonemptiness of the spectrum (`spectrum_nonempty`) and the Gelfand--Mazur theorem (`gelfandMazurStarAlgEquiv`), matching the paper's normalization $\|e\| = 1$—are stated explicitly.

## Section-to-Module Mapping

| Source Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 2 | [`Basic.lean`](Papers/arxiv_2409_15681/Basic.lean) | $C^*$-algebra examples ($\mathbb{C}$, $C(X, \mathbb{C})$, $C_0(X, \mathbb{C})$, $\mathfrak{B}(H)$, $M_n(\mathbb{C})$); Neumann geometric series (`geometric_series_isUnit`, `isUnit_of_norm_sub_lt`, `isUnit_smul_one_sub_of_norm_lt`); openness and continuity of inversion on $G(A)$ (`isOpen_units_set`, `inv_monoidHom_and_continuous`); polynomial spectral mapping (`spectrum_polynomial_aeval`); compactness and nonemptiness of $\sigma(a)$ (`spectrum_isCompact`, `spectrum_nonempty`); Gelfand--Mazur theorem (`gelfandMazurStarAlgEquiv`); Gelfand spectral radius formula (`spectralRadius_formula`); uniqueness of $C^*$-norm (`cstarAlgebra_norm_unique`). |
| Sections 3–4 | [`SpectrumAndGelfand.lean`](Papers/arxiv_2409_15681/SpectrumAndGelfand.lean) | Character space `algebraSpectrum` and equivalences with unital/nonzero $*$-homomorphisms (`algebraSpectrumEquivStarAlgHom`, `algebraSpectrumEquivNonZeroHom`); automatic contractivity, continuity, and norm-1 property (`nonUnitalStarAlgHom_norm_le`, `nonUnitalStarAlgHom_continuous`, `starAlgHom_opNorm_eq_one`); weak-$*$ compactness (`algebraSpectrum_compactSpace`); closedness of closed ideals under `star` and $\mathbb{C}$-scaling, quotient universal property, and first isomorphism theorem (`quotient_existsUnique_starAlgHom`, `quotientKerStarAlgEquiv`); $\sigma(a) = \{\phi(a) : \phi \in \widehat{A}\}$ (`spectrum_eq_range_characterSpace`); Gelfand transform isometric $*$-isomorphism (`gelfandIsometricStarAlgEquiv`); point-evaluation homeomorphism (`evalHomeomorphCharacterSpace`). |
| Section 5 | [`CategoricalGelfandNaimark.lean`](Papers/arxiv_2409_15681/CategoricalGelfandNaimark.lean) | Category `CommCStarAlg` of unital commutative complex $C^*$-algebras; isomorphism characterizations (`compHausIsoEquivHomeomorph`, `commCStarAlgIsoEquivStarAlgEquiv`, `commCStarAlg_iso_isometry`); functors `specFunctor` and `continuousMapFunctor`; natural isomorphisms `gelfandTransformNatIso`, `evalHomeoNatIso`, `evalHomeoOpNatIso`; categorical Gelfand--Naimark equivalence `gelfandNaimarkEquivalence : CompHaus.{u}ᵒᵖ ≌ CommCStarAlg.{u}` and existence corollary (`exists_compHaus_starAlgEquiv_continuousMap`); concrete witnesses on `Circle` and `Fin 2 → ℂ`. |
| Section 6 | [`Applications.lean`](Papers/arxiv_2409_15681/Applications.lean) | Zariski closed sets `maximalZeroLocus` on `MaximalSpectrum A`; Nullstellensatz-style homeomorphisms `evalKerHomeomorphMaximal : X ≃ₜ MaximalSpectrum C(X, ℂ)` (proved directly as a closed map) and `maximalSpectrumHomeomorphCharacterSpace`; order-reversing bijection between closed subsets of $X$ and norm-closed ideals of $C(X, \mathbb{C})$ (`closedSetEquivClosedIdeal`, `closedSetOrderIsoClosedIdeal`) and quotient identification `continuousMapQuotIdealOfSetEquiv`; equality $r(a) = \|a\|$ (`commCStarAlgebra_spectralRadius_eq_nnnorm`); spectral inclusions for self-adjoint, unitary, projection, and positive elements (`spectrum_subset_real_of_isSelfAdjoint`, `spectrum_subset_circle_of_unitary`, `spectrum_subset_zero_one_of_isStarProjection`, `spectrum_subset_nonneg_real_of_isPositiveElement`). |
| Umbrella | [`../arxiv-2409.15681.lean`](Papers/arxiv_2409_15681/) | Re-exports all four modules above. |
