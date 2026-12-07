# Invariant Metrics on Nilpotent Lie Algebras (`arXiv:2409.09017v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Section 2, Proposition 2.1 (Equation (19), line 471 of `main.tex` in `arXiv:2409.09017v1`)**:
   - **Printed statement**: Equation (19) defines the bilinear form on $\mathfrak{h} \oplus \mathfrak{a} \oplus \mathfrak{h}^*$ as
     $$B(x + u + \alpha, y + v + \beta) = \alpha(x) + \beta(x) + B_{\mathfrak{a}}(u, v),$$
     and states that $B$ is a symmetric and non-degenerate bilinear form.
   - **Note**: Because $\alpha(x)$ is evaluated at $x$ rather than $y$, the literal formula $\alpha(x) + \beta(x) + B_{\mathfrak{a}}(u, v)$ is neither linear in its first argument, nor symmetric, nor non-degenerate (for instance, every element $(0, 0, \alpha)$ lies in the left radical since $\alpha(0) + \beta(0) + B_{\mathfrak{a}}(0, v) = 0$). Comparing with Equations (13) and (16) immediately preceding Proposition 2.1 in the same section, the intended pairing is
     $$B(x + u + \alpha, y + v + \beta) = \alpha(y) + \beta(x) + B_{\mathfrak{a}}(u, v).$$
   - **Lean counterexample & repaired formalization**:
     - Counterexample: `Papers.arxiv_2409_09017.not_add_left_literalMetricaXPairing`, `Papers.arxiv_2409_09017.not_symm_literalMetricaXPairing`, and `Papers.arxiv_2409_09017.exists_left_radical_literalMetricaXPairing` in `Papers/arxiv_2409_09017/Errata.lean`.
     - Amended definitions and theorems: `Papers.arxiv_2409_09017.extBilinForm`, `Papers.arxiv_2409_09017.isSymm_extBilinForm`, `Papers.arxiv_2409_09017.nondegenerate_extBilinForm`, and `Papers.arxiv_2409_09017.lieInvariant_extLieBilinForm_iff` in `Papers/arxiv_2409_09017/QuadraticNilpotent.lean`.

2. **Section 2.1, Worked Example (line 653 of `main.tex` in `arXiv:2409.09017v1`)**:
   - **Printed statement**: Line 653 states that the invariant metric $B$ on the 9-dimensional Heisenberg extension $\mathfrak{h}(\lambda_\xi, \mu_\xi, \varphi, \operatorname{ad}_{\mathfrak{h}}^*)$ has non-zero basis pairings $B(x_j, u_k) = -\xi \delta_{jk}$ and $B(u_j, u_k) = B(x_j, \alpha_k) = \delta_{jk}$ for all $j, k \in \{1, 2, 3\}$.
   - **Note**: Pulling back the canonical metric $B_0((x, u, \alpha), (y, v, \beta)) = \alpha(y) + \beta(x) + B_{\mathfrak{a}}(u, v)$ along the Lie algebra isomorphism $\Psi(x, u, \alpha) = (x, u - L(x), \alpha)$ with $L(x_j) = \xi u_j$ (as constructed in Proposition 2.4) yields $B_{\mathfrak{a}}(u - L(x), v - L(y)) = B_{\mathfrak{a}}(u, v) - B_{\mathfrak{a}}(L(x), v) - B_{\mathfrak{a}}(u, L(y)) + B_{\mathfrak{a}}(L(x), L(y))$, which includes the diagonal term $B(x_j, x_k) = \xi^2 \delta_{jk}$. Omitting $B(x_j, x_k) = \xi^2 \delta_{jk}$ breaks Lie-invariance whenever $\xi \neq 0$ (for example, when $\xi = 1$, $B([x_1, x_2], x_3) = -4 \neq -3 = -B(x_2, [x_1, x_3])$).
   - **Lean counterexample & repaired formalization**:
     - Counterexample: `Papers.arxiv_2409_09017.literalHeisExtMetric` and `Papers.arxiv_2409_09017.not_lieInvariant_literalHeisExtMetric` in `Papers/arxiv_2409_09017/Errata.lean`.
     - Amended definitions and theorems: `Papers.arxiv_2409_09017.heisExtMetric`, `Papers.arxiv_2409_09017.isSymm_heisExtMetric`, `Papers.arxiv_2409_09017.nondegenerate_heisExtMetric`, and `Papers.arxiv_2409_09017.lieInvariant_heisExtMetric` in `Papers/arxiv_2409_09017/HeisenbergExample.lean`.

## Source & Attribution

- **Title**: *Invariant Metrics on Nilpotent Lie algebras*
- **Author(s)**: R. García-Delgado
- **Copyright**: Copyright © 2024 R. García-Delgado (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.09017 (`arXiv:2409.09017v1`, 2024-09-13); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, examples, and main theorems of R. García-Delgado, *Invariant Metrics on Nilpotent Lie algebras* (`arXiv:2409.09017v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

- **Section 1** (`AbelianExtension.lean`, `CentralSeries.lean`): Split abelian extensions $\mathfrak{h}(\lambda, \mu, \varphi, \rho)$ on $\mathfrak{h} \oplus \mathfrak{a} \oplus \mathfrak{i}$, low-degree coboundary operators, Jacobi identity characterization (`Prop. 1.1`), cohomological isomorphism criterion (`Prop. 1.2`), ascending and descending central series, and canonical abelian ideals $\mathfrak{i}(\mathfrak{g})$ and $\mathfrak{J}(\mathfrak{g})$ (`Lemma 1.3(i)–(iv)`).
- **Section 2** (`QuadraticNilpotent.lean`, `NilpotentClassification.lean`, `HeisenbergExample.lean`): Canonical invariant metric on $\mathfrak{h}(\lambda, \mu, \varphi, \operatorname{ad}_{\mathfrak{h}}^*)$, invariance characterization and Witt-complement realization of every finite-dimensional nilpotent quadratic Lie algebra over a field of characteristic $\neq 2$ (`Prop. 2.1`), existence and uniqueness of $\lambda_\varphi$ (`Prop. 2.2`), two cohomological sufficient criteria for admitting an invariant metric (`Prop. 2.3`, `Prop. 2.4`), and the 9-dimensional nilpotent quadratic Lie algebra extending the 3-dimensional Heisenberg algebra (Section 2.1).
- **Section 3** (`CurrentLieAlgebra.lean`): Centroid invariance of $\mathfrak{J}(\mathfrak{g})$ and properties of the induced bilinear form $\varepsilon : \mathcal{S} \times \mathcal{S} \to \operatorname{Cent}(\mathfrak{h})$ when the current Lie algebra $\mathfrak{g} \otimes \mathcal{S}$ admits an invariant metric (`Theorem 3.1`).
- **Section 4** (`UnitalAlgebra.lean`): Existence of a nonzero symmetric invariant bilinear form $f$ on any finite-dimensional nontrivial nilpotent Lie algebra, equivalence between non-degeneracy of $f$ and simplicity of the unital non-associative algebra $\mathcal{A}_f = \mathbb{F} \times \mathfrak{g}$ when $\dim \mathfrak{g} > 1$ (`Theorem 4.1(i)`), and Lie algebra isomorphism $\mathcal{A}_f / \mathbb{F}(1, 0) \simeq \mathfrak{g}$ under the commutator bracket (`Theorem 4.1(ii)`).

## Section-to-Module Map

| Paper Reference | Formalized Declarations | Lean Module |
| --- | --- | --- |
| Section 1, Equations (4)–(10) | `IsCocycleOne`, `dTrivialOne`, `dTrivialTwo`, `ePhiOne`, `ePhiTwo`, `dModOne`, `dModTwo`, `ePhiTwo_dTrivialOne` | `Papers/arxiv_2409_09017/AbelianExtension.lean` |
| Section 1, Proposition 1.1 | `AbelianExt`, `extBracket`, `isJacobi_extBracket_iff`, `IsExtCocycle`, `AbelianExtLieAlgebra` | `Papers/arxiv_2409_09017/AbelianExtension.lean` |
| Section 1, Proposition 1.2 | `IsExtCocycle.add_coboundary`, `cohomologous_lieEquiv` | `Papers/arxiv_2409_09017/AbelianExtension.lean` |
| Section 1, Lemma 1.3 | `upperCentralSeries`, `idealI`, `idealJ`, `idealI_le_idealJ`, `idealJ_eq_sup_inf`, `isLieAbelian_idealJ`, `lie_idealJ_le_idealI`, `orthogonal_idealI_eq_idealJ` | `Papers/arxiv_2409_09017/CentralSeries.lean` |
| Section 2, Proposition 2.1 (invariance) | `extBilinForm`, `extLieBilinForm`, `isSymm_extBilinForm`, `nondegenerate_extBilinForm`, `lieInvariant_extLieBilinForm_iff` | `Papers/arxiv_2409_09017/QuadraticNilpotent.lean` |
| Section 2, Proposition 2.1 (realization) | `IsTotallyIsotropic`, `exists_isCompl_totallyIsotropic`, `exists_abelianExt_isometric_of_isNilpotent` | `Papers/arxiv_2409_09017/NilpotentClassification.lean` |
| Section 2, Proposition 2.2 | `lambdaPhi`, `lambdaPhi_spec`, `lambdaPhi_unique` | `Papers/arxiv_2409_09017/QuadraticNilpotent.lean` |
| Section 2, Proposition 2.3 | `admits_invariantMetric_of_coboundary_ker` | `Papers/arxiv_2409_09017/QuadraticNilpotent.lean` |
| Section 2, Proposition 2.4 | `admits_invariantMetric_of_coboundary_cyclic` | `Papers/arxiv_2409_09017/QuadraticNilpotent.lean` |
| Section 2.1, Worked Example | `TauCeti.heisenberg`, `heisPhi`, `heisLam`, `heisMu`, `heisExtCocycle`, `heisExtLieAlg`, `heisExtMetric`, `heisExtLieAlg_lowerCentralSeries_five`, `heisExtLieAlg_idealJ_iff` | `Papers/arxiv_2409_09017/HeisenbergExample.lean` |
| Section 3, Theorem 3.1 | `centroid`, `centroid_maps_lowerCentralSeries`, `centroid_maps_upperCentralSeries`, `centroid_maps_idealJ`, `exists_centroid_bilinMap_of_current_quadratic` | `Papers/arxiv_2409_09017/CurrentLieAlgebra.lean` |
| Section 4, Equation (32) & existence | `bilinAdAction`, `bilinAdAction_eq_zero_iff_lieInvariant`, `exists_nonzero_invariant_symm_bilinForm` | `Papers/arxiv_2409_09017/UnitalAlgebra.lean` |
| Section 4, Theorem 4.1 | `BilinExtension`, `IsTwoSidedIdeal`, `IsSimpleUnitalAlgebra`, `nondegenerate_iff_isSimpleUnitalAlgebra`, `CommutatorLie`, `unitIdeal`, `quotientUnitLieEquiv` | `Papers/arxiv_2409_09017/UnitalAlgebra.lean` |
