# The Essence of de Rham Cohomology (`arXiv:2411.06296`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Essence of de Rham Cohomology*
- **Author(s)**: Alice Petrov
- **Copyright**: Copyright © 2024 Alice Petrov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.06296 (`arXiv:2411.06296v1`); arXiv math.AT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, lemmas, propositions, theorems,
corollaries, and computational examples of Alice Petrov, *The Essence of de Rham Cohomology*
(`arXiv:2411.06296`), strictly inside `namespace Papers.arxiv_2411_06296` on canonical smooth
manifold, differential form, de Rham cohomology, orientation, Poincaré pairing, and singular
(co)homology types.

All results compile with zero `sorry`s **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) — no additional axioms are introduced. Two statement
clarifications in `sections/tools/kunneth_formula.tex` (`arXiv:2411.06296`) — the omitted
finiteness hypothesis in Theorem 3.4 and the `H^0(S^1) = 0` typographical slip in the torus
example — are documented with compiling Lean counterexamples and sharp repairs under
[Formalization Notes](#formalization-notes) below.

## Module Map

| File | Source sections | Key formalized results |
| :--- | :--- | :--- |
| [DeRhamCohomology.lean](Papers/arxiv_2411_06296/DeRhamCohomology.lean) | `sections/1-de_rham_cohomology.tex` (Section 2) | Punctured plane `ℝ² \ {0}` angular `1`-form and circle period `2π ≠ 0`; exact `1`-form path splitting `C = C₁ + C₂`; `d² = 0`, `H^k(M)`, `H^k_c(M)`, graded algebra `H^*(M)`, diffeomorphism invariance; Proposition 2.1 (`prop_2_1_counting_connected_components`), Corollary 2.1.1 (`cor_2_1_1_connected_degree_zero`), Proposition 2.2 (`prop_2_2_vanishing_above_dim`), and `H^k(ℝ¹)` |
| [MayerVietoris.lean](Papers/arxiv_2411_06296/MayerVietoris.lean) | `sections/tools/mayer_vietoris.tex`, `sections/proofs/mayer_vietoris_proof.tex` | Lemma 4.1 (`lemma_4_1_zigzag_lemma`, `zigzagDelta`); Theorem 3.1 (`mayerVietoris_part1_injective`, `mayerVietoris_part2_exact`, `mayerVietoris_part3_surjective`, `thm_3_1_mayer_vietoris_shortExact`, `thm_3_1_mayer_vietoris_longExact`); circle cohomology `H^k(S¹)` (`example_circle_cohomology`, `example_circle_finrank`) |
| [HomotopyInvariance.lean](Papers/arxiv_2411_06296/HomotopyInvariance.lean) | `sections/tools/homotopy_invariance.tex`, `sections/proofs/homotopy_invariance_proof.tex` | Theorem 3.2 (`thm_3_2_section_reduction`, `thm_3_2_homotopy_axiom`); Corollary 3.2.1 (`cor_3_2_1_homotopy_equivalence`); Corollary 3.2.2 (`cor_3_2_2_poincare_lemma_euclidean`, `cor_3_2_2_poincare_lemma_contractible`); punctured plane `ℝ² \ {p}` (`example_puncturedPlaneAt_cohomology`, `example_puncturedPlaneAt_finrank`) |
| [PoincareDuality.lean](Papers/arxiv_2411_06296/PoincareDuality.lean) | `sections/tools/poincare_duality.tex`, `sections/proofs/poincare_duality_proof.tex` | Natural bilinear pairing (`poincare_pairing_bilinear`), compact finite-dimensionality & Betti symmetry (`compact_oriented_finiteDimensional`, `compact_betti_symmetry`), Theorem 3.3 (`thm_3_3_poincare_duality`, `thm_3_3_poincare_duality_sub`, `thm_3_3_poincare_duality_int`), reverse-duality failure on `Σ _ : ℕ, ℝ` (`reverse_poincare_duality_not_surjective`, `reverse_poincare_duality_no_linear_equiv`), Corollary 3.3.1 (`cor_3_3_1_connected_compact_support`, `cor_3_3_1_compact_connected`) |
| [KunnethFormula.lean](Papers/arxiv_2411_06296/KunnethFormula.lean) | `sections/tools/kunneth_formula.tex`, `sections/proofs/kunneth_formula_proof.tex` | Cross-product and Künneth homomorphisms (`kunnethFormCrossProduct`, `kunneth_cross_product`, `kunneth_degree_map`, `kunneth_algebra_hom`); unconditioned Theorem 3.4 counterexample (`sigma_real_standing_hypotheses`, `thm_3_4_unconditioned_counterexample`); repaired Theorem 3.4 (`thm_3_4_kunneth_formula`, `thm_3_4_kunneth_algebra`, compact-factor versions); torus `T² = S¹ × S¹` (`example_circle_H0_nontrivial`, `example_torus_cohomology`, `example_torus_finrank`) |
| [DeRhamTheoremTools.lean](Papers/arxiv_2411_06296/DeRhamTheoremTools.lean) | `sections/3-de_rham_theorem.tex` (§5.1–5.2, Lemmas 5.5–5.6) | Lemma 5.1 (`lemma_5_1_smooth_singular_*`); Lemma 5.2 (`lemma_5_2_stokes_for_chains`, `singularCohomologyRealEquivDualHomology`, `deRhamHomomorphism`); Lemma 5.3 (`lemma_5_3_a_naturality`, `lemma_5_3_b_mayer_vietoris`); `IsDeRhamManifold`, `IsDeRhamOpen`, `IsDeRhamCover`, `IsDeRhamBasis`; Lemma 5.5 (`lemma_5_5_disjoint_union_de_rham`); Lemma 5.6 (`lemma_5_6_convex_open_de_rham`); binary Mayer–Vietoris gluing (`isDeRhamManifold_of_union`, `isDeRhamOpen_sup`) |
| [DeRhamTheorem.lean](Papers/arxiv_2411_06296/DeRhamTheorem.lean) | `sections/3-de_rham_theorem.tex` (Theorem 5.4, Parts 1–4) | Part 1 (`thm_5_4_part1_base_case`, `thm_5_4_part1_two_sets`, `thm_5_4_part1_finite_deRham_cover`), Part 2 (`thm_5_4_part2_deRham_basis`), Part 3 (`thm_5_4_part3_open_euclidean`, `thm_5_4_part3_open_model`), Part 4 (`thm_5_4_part4_manifold`), Theorem 5.4 (`thm_5_4_de_rham_theorem`, `thm_5_4_de_rham_equiv`), and `Circle` / `ℝⁿ` witnesses |
| [../arxiv-2411.06296.lean](Papers/arxiv_2411_06296/) | — | Root barrel exporting all seven modules above |

## Formalization Notes

1. **Theorem 3.4 — Finiteness Hypothesis in the Künneth Formula** (`sections/tools/kunneth_formula.tex:3-9`, `arXiv:2411.06296`):
   - **Statement clarification**: Theorem 3.4 states $H^*(M \times N) = H^*(M) \otimes H^*(N)$ and $H^k(M \times N) = \bigoplus_{p+q=k} H^p(M) \otimes H^q(N)$ without explicitly listing a finite-dimensionality or finite-good-cover assumption (which is used in `sections/proofs/kunneth_formula_proof.tex:1`, *"assuming that the manifolds $M$ and $F$ have finite good covers"*). Without a finiteness hypothesis, the algebraic tensor product $H^0(M) \otimes_{\mathbb{R}} H^0(N)$ does not surject onto $H^0(M \times N)$ when both factors have infinitely many connected components.
   - **Formal counterexample under standing hypotheses** (`KunnethFormula.lean`): Taking $M = N = \coprod_{n \in \mathbb{N}} \mathbb{R}$ (`Σ _ : ℕ, ℝ`), `Papers.arxiv_2411_06296.sigma_real_standing_hypotheses` verifies all standing manifold hypotheses (nonempty, Hausdorff, $\sigma$-compact, second-countable, boundaryless smooth $1$-manifold over $\mathbb{R}$), and `Papers.arxiv_2411_06296.thm_3_4_unconditioned_counterexample` proves that the degree-$0$ Künneth map `kunnethDegreeMap` is not surjective (the diagonal-block indicator class `diagonalSigmaClass` is not in its range) and the graded Künneth algebra homomorphism `kunnethAlgHom` is not bijective.
   - **Sharp repairs** (`KunnethFormula.lean`): Under degreewise finite-dimensional de Rham cohomology on either factor (plus Hausdorff and $\sigma$-compactness), `Papers.arxiv_2411_06296.thm_3_4_kunneth_formula`, `thm_3_4_kunneth_formula_left`, `thm_3_4_kunneth_algebra`, and `thm_3_4_kunneth_algebra_left` establish the full Künneth isomorphism; compact-factor corollaries are provided by `thm_3_4_kunneth_formula_compact_left`, `thm_3_4_kunneth_formula_compact_right`, `thm_3_4_kunneth_algebra_compact_left`, and `thm_3_4_kunneth_algebra_compact_right`.

2. **Torus Example — Printed Value $H^0(S^1) = 0$** (`sections/tools/kunneth_formula.tex:14`, `arXiv:2411.06296`):
   - **Statement clarification**: Line 14 prints *"Since $H^0(S^1) = 0$ and $H^1(S^1) = \mathbb{R}$"* in the torus calculation, whereas $S^1$ is connected so $H^0(S^1) \cong \mathbb{R}$ (as established in `sections/tools/mayer_vietoris.tex:149-152` and used immediately on lines 16–22 of `kunneth_formula.tex` to compute $H^0(T^2) = \mathbb{R} \otimes \mathbb{R} = \mathbb{R}$ and $H^1(T^2) = (\mathbb{R} \otimes \mathbb{R}) \oplus (\mathbb{R} \otimes \mathbb{R})$).
   - **Formal witness and torus computation** (`KunnethFormula.lean`): `Papers.arxiv_2411_06296.example_circle_H0_nontrivial` proves `Nontrivial (deRhamCohomology (𝓡 1) Circle 0) ∧ Module.finrank ℝ (deRhamCohomology (𝓡 1) Circle 0) = 1`, and `example_torus_H0`, `example_torus_H1`, `example_torus_H2`, `example_torus_cohomology`, and `example_torus_finrank` formalize the intended torus cohomology calculation.

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2411_06296'
```
