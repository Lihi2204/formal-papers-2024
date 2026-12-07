# Multiplicatively Spectrum-Preserving Maps on $C^*$-Algebras (`arXiv:2404.04563v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Michiya Mori and Shiho Oi, *Multiplicatively spectrum-preserving maps on
$C^*$-algebras* (`arXiv:2404.04563v1`), completely proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

See `## Formalization Notes` (none).

## Source & Attribution

- **Title**: *Multiplicatively spectrum-preserving maps on $C^{*}$-algebras*
- **Author(s)**: Michiya Mori, Shiho Oi
- **Copyright**: Copyright © 2024 Michiya Mori, Shiho Oi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.04563 (`arXiv:2404.04563v1`); arXiv math.OA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All results in `main.tex` (`arXiv:2404.04563v1`) are formalized
without `sorry` or additional axioms, on Mathlib's canonical `CStarAlgebra`, `selfAdjoint`,
`unitary`, `spectrum`, `IsStrictlyPositive`, and continuous functional calculus carriers, together
with reusable `CStarAlgebra` Jordan isometry, Thompson metric, and Hatori–Molnár rigidity modules in
`PaperLib/Analysis/CStarAlgebra/`:

- **Theorem 1**:
  `Papers.arxiv_2404_04563.exists_centralSymmetry_jordanIso_of_surjective_spectrum_mul_eq` —
  every surjective map $\phi \colon A_{\mathrm{sa}} \to B_{\mathrm{sa}}$ between the self-adjoint
  parts of unital $C^*$-algebras satisfying $\sigma(\phi(a)\phi(b)) = \sigma(ab)$ for all
  $a, b \in A_{\mathrm{sa}}$ factors as $\phi(a) = s J(a)$ for a central symmetry
  $s \in B_{\mathrm{sa}}$ ($s \in \mathcal{U}(B) \cap Z(B)$) and a Jordan isomorphism
  $J \colon A_{\mathrm{sa}} \to B_{\mathrm{sa}}$.
- **Equation (1) & Complete Equivalence**:
  `selfAdjoint.IsJordanIso.spectrum_mul_eq` and
  `Papers.arxiv_2404_04563.surjective_spectrum_mul_eq_iff`.
- **Lemma 2**:
  `Papers.arxiv_2404_04563.sqrt_mul_eq_zero_of_mul_eq_zero` and
  `Papers.arxiv_2404_04563.mul_sqrt_eq_zero_of_mul_eq_zero`.
- **Equation (2)** (`\label{abba}`, Jacobson's lemma):
  `Papers.arxiv_2404_04563.spectrum_mul_diff_zero_comm`.
- **Lemma 3**:
  `Papers.arxiv_2404_04563.forall_isSelfAdjoint_spectrum_mul_subset_real_iff`.
- **Lemma 4**:
  `Papers.arxiv_2404_04563.mem_spectrum_add_iff_of_forall_isStrictlyPositive_spectrum_mul_eq`.
- **Corollary 5**:
  `Papers.arxiv_2404_04563.max_norm_add_le_or_norm_add_eq`.
- **Lemma 6**:
  `Papers.arxiv_2404_04563.eq_of_forall_isStrictlyPositive_spectrum_mul_eq`.

## Module Map

- `Papers/arxiv_2404_04563.lean`: umbrella export for the paper formalization.
- `Papers/arxiv_2404_04563/SpectralCharacterization.lean`: Section 2 spectral characterizations
  (Lemmas 2–4, Corollary 5, Lemma 6, and Jacobson's lemma).
- `Papers/arxiv_2404_04563/MainTheorem.lean`: Theorem 1, the converse and complete equivalence
  combining Equation (1) with Theorem 1, and a noncommutative intended-domain non-vacuity witness
  on $\mathrm{M}_2(\mathbb{C})$.
- `PaperLib/Analysis/CStarAlgebra/JordanIsometry.lean`: self-adjoint Jordan product and
  isomorphisms, complexification, multiplicative spectrum preservation via Bergman's identity,
  and Kadison's self-adjoint Banach–Stone theorem.
- `PaperLib/Analysis/CStarAlgebra/ThompsonMetric.lean`: Thompson's part metric, point
  reflections, Kubo–Ando geometric mean, and Väisälä's reflection theorem on $A_+^{-1}$.
- `PaperLib/Analysis/CStarAlgebra/ThompsonIsometry.lean`: exponential tangent norm recovery
  and the Hatori–Molnár classification and positively homogeneous rigidity theorem.
