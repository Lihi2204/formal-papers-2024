# Tensor Products of Archimedean Riesz Spaces: a Representational Approach

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anthony W. Wickstead, *Tensor products of Archimedean Riesz spaces: a representational approach* (`arXiv:2402.04934`, *Proceedings of the American Mathematical Society, Series B*, 2025, DOI: [10.1090/bproc/251](https://doi.org/10.1090/bproc/251)).

## Mathematical Overview & Scope

This formalization covers all definitions, lemmas, propositions, theorems, and corollaries of the paper in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Factorization of Riesz Bimorphisms into Continuous Function Spaces**:
   - Definition and properties of the natural bilinear embedding $\chi : C(X) \times C(Y) \to C(X \times Y)$, $\chi(f, g)(x, y) = f(x) g(y)$.
   - Urysohn-type separation inside uniformly dense unital Riesz subspaces $E \subseteq C(X)$ on compact Hausdorff spaces.
   - Schaefer's factorization theorem showing every Riesz bimorphism $\phi : E \times F \to C(Z)$ from dense unital Riesz subspaces $E \subseteq C(X)$ and $F \subseteq C(Y)$ factors uniquely as $\phi = T \circ \chi$ for a Riesz homomorphism $T : C(X \times Y) \to C(Z)$, and injectivity of $T$ when $\phi(\mathbf{1}_X, \mathbf{1}_Y) = \mathbf{1}_Z$ and $\phi$ is bi-injective.
2. **Uniqueness of Archimedean Riesz Tensor Products**:
   - Comparison and Riesz isomorphism between $E \overline{\otimes}_\chi F \subseteq C(X \times Y)$ and $E \overline{\otimes}_\phi F \subseteq G$ via the Krein–Kakutani representation of principal order ideals.
   - General uniqueness theorem: for arbitrary Archimedean Riesz spaces $E, F, G_1, G_2$ and bi-injective Riesz bimorphisms $\phi_i : E \times F \to G_i$, the generated Riesz subspaces $E \overline{\otimes}_{\phi_1} F$ and $E \overline{\otimes}_{\phi_2} F$ are uniquely Riesz isomorphic via a map identifying $\phi_1(x, y)$ with $\phi_2(x, y)$.
3. **Existence, Universal Property, and Density Theorems**:
   - Construction of a bi-injective Riesz bimorphism $E \times F \to S(\Omega(E) \times \Omega(F))$ via the Ogasawara–Maeda representation into the Archimedean Riesz space $S(\Sigma)$ of continuous functions on dense open subsets.
   - Construction of the Archimedean Riesz tensor product $E \overline{\otimes} F$ and verification of Fremlin's four characterizing properties: Archimedean Riesz space structure, injective embedding of the algebraic tensor product $E \otimes_{\mathbb{R}} F$, Riesz generation by $E \otimes_{\mathbb{R}} F$, and the universal property for Riesz bimorphisms into Archimedean Riesz spaces.
   - Sublattice identification $E_0 \overline{\otimes} F_0 \cong \langle E_0 \otimes F_0 \rangle_{\mathrm{Riesz}} \subseteq E \overline{\otimes} F$, principal-ideal uniform approximation by algebraic tensors, and supremum approximation $c = \sup \{a \otimes b : a \in E_+, b \in F_+, a \otimes b \le c\}$ for every $0 \ne c \in (E \overline{\otimes} F)_+$.

## Module & Source Mapping

| Source Reference | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 ($\chi$, $S(\Sigma)$, Ogasawara–Maeda) | `Papers/arxiv_2402_04934/ContinuousMapFactorization.lean`, `TensorProductProperties.lean` | `natProdBilin`, `isRieszBimorphism_natProdBilin`, `isBiInjective_natProdBilin`, `ogasawaraRieszHom`, `ogasawaraProdBilin` |
| Section 3, Theorem 3.1 (`\ref{Schaefer}`) | `Papers/arxiv_2402_04934/ContinuousMapFactorization.lean` | `existsUnique_rieszHom_comp_natProdBilin` |
| Section 3, Lemma 3.2 (`\ref{Urysohn}`) | `Papers/arxiv_2402_04934/ContinuousMapFactorization.lean` | `exists_mem_rieszSubspace_urysohn` |
| Section 3, Proposition 3.3 | `Papers/arxiv_2402_04934/ContinuousMapFactorization.lean` | `injective_of_natProdBilin_factorization` |
| Section 3, Definition ($E \overline{\otimes}_\phi F$) | `Papers/arxiv_2402_04934/OrderUnitUniqueness.lean` | `rieszTensorProdOf` |
| Section 3, Theorem 3.4 (`\ref{oucase}`) | `Papers/arxiv_2402_04934/OrderUnitUniqueness.lean` | `existsUnique_rieszHom_rieszTensorProdOf_natProdBilin`, `rieszEquiv_rieszTensorProdOf_natProdBilin` |
| Section 3, Corollary 3.5 (`\ref{ouunique}`) | `Papers/arxiv_2402_04934/OrderUnitUniqueness.lean` | `existsUnique_rieszEquiv_rieszTensorProdOf_dense` |
| Section 3, Theorem 3.6 (`\ref{uniqueness}`) | `Papers/arxiv_2402_04934/OrderUnitUniqueness.lean` | `existsUnique_rieszEquiv_rieszTensorProdOf` |
| Section 3, Lemma 3.7 (`\ref{startpoint}`) | `Papers/arxiv_2402_04934/TensorProductProperties.lean` | `exists_archimedean_biInjective_rieszBimorphism` |
| Section 1 (1)–(4) & Section 3, Definition ($E \overline{\otimes} F$) | `Papers/arxiv_2402_04934/TensorProductProperties.lean` | `RieszTensorProd`, `rieszTensorBilin`, `rieszTensorAlgebraicMap_injective`, `span_range_rieszTensorAlgebraicMap_eq_top` |
| Section 3, Proposition 3.8 | `Papers/arxiv_2402_04934/TensorProductProperties.lean` | `rieszTensorSubspaceEquiv` |
| Section 3, Theorem 3.9 | `Papers/arxiv_2402_04934/TensorProductProperties.lean` | `existsUnique_rieszHom_rieszTensorProd` |
| Section 3, Proposition 3.10 | `Papers/arxiv_2402_04934/TensorProductProperties.lean` | `exists_mem_range_algebraic_abs_le` |
| Section 3, Proposition 3.11 | `Papers/arxiv_2402_04934/TensorProductProperties.lean` | `isLUB_pure_nonneg_le` |

## Source & Attribution

- **Title**: *Tensor Products of Archimedean Riesz Spaces: a Representational Approach*
- **Author(s)**: Anthony W. Wickstead
- **Copyright**: Copyright © 2025 Anthony W. Wickstead (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.04934 (`arXiv:2402.04934v1`); DOI: https://doi.org/10.1090/bproc/251; *Proceedings of the American Mathematical Society, Series B* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
