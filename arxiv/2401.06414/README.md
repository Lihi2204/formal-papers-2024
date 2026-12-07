# A note on the atomicity of arithmeticity (`arXiv:2401.06414v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael Hoefnagel and Pierre-Alain Jacqmin, *"A note on the atomicity of arithmeticity"* (`arXiv:2401.06414v1`).

## Source & Attribution

- **Title**: *A note on the atomicity of arithmeticity*
- **Author(s)**: Michael Hoefnagel, Pierre-Alain Jacqmin
- **Copyright**: Copyright © 2024 Michael Hoefnagel, Pierre-Alain Jacqmin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.06414 (`arXiv:2401.06414v1`); arXiv math.CT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, corollaries, and remark counterexamples in `arXiv:2401.06414v1` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2401_06414`, built directly on canonical matrix-property and universal-algebraic foundations in `PaperLib.CategoryTheory.MatrixProperty.{Basic,Taxonomy,Varieties}` and `Mathlib`.

## Section-to-Module Map

| Source section / label | Lean module | Key declarations (`Papers.arxiv_2401_06414.*`) |
|:--- |:--- |:--- |
| Section 2: $(M_n)$ & $\mathsf{M}_n$ | `Papers/arxiv_2401_06414/StrongMajority.lean` | `HasStrongMajorityProperty`, `strongMajorityMatrix`, `strongMajorityMatrix_three_eq_majority`, `strongMajorityMatrix_four_left`, `strongMajorityMatrix_four_right` |
| Proposition 2.1 (`proposition: Mn`) | `Papers/arxiv_2401_06414/StrongMajority.lean` | `hasStrongMajorityProperty_iff_holdsIn` |
| Proposition 2.2 (`proposition: strict implications lex context`) | `Papers/arxiv_2401_06414/StrongMajority.lean` | `not_isDegenerate_strongMajorityMatrix`, `strongMajorityMatrix_succ_impliesLex`, `not_strongMajorityMatrix_impliesLex_succ`, `strongMajorityMatrix_strict_chain` |
| Proposition 2.3 (`proposition: non-trivial two row matrix is Mal'tsev`) | `Papers/arxiv_2401_06414/StrongMajority.lean` | `twoRow_trichotomy_mclex` |
| Proposition 2.4 (`proposition: M implies Mal`) | `Papers/arxiv_2401_06414/StrongMajority.lean` | `not_impliesLex_maltsev_iff_forall_twoRow_isAntiTrivial` |
| Proposition 2.5 (`proposition: mal-maj lex division`) | `Papers/arxiv_2401_06414/StrongMajority.lean` | `mal_or_strongMajority_impliesLex` |
| Theorem 3.1 (`theorem: maj implies Mn`) | `Papers/arxiv_2401_06414/RegularAtomicity.lean` | `pullback_factorisation_of_hasStrongMajorityProperty`, `isMajorityCategory_implies_hasStrongMajorityProperty`, `majority_equivReg_strongMajorityMatrix`, `strongMajorityMatrix_equivReg_mcreg` |
| Corollary 3.2 (`corollary: implies Mal or is implied by Maj`) | `Papers/arxiv_2401_06414/RegularAtomicity.lean` | `not_majority_impliesReg_maltsev`, `impliesReg_mal_or_maj_impliesReg`, `relMatrix_impliesReg_mal_or_maj_impliesReg` |
| Remark 3.3 (Goursat vs. regular matrix properties) | `Papers/arxiv_2401_06414/RegularAtomicity.lean` | `implicationAlgebra_not_difunctional`, `chainFourLattice_not_threePermutable` |
| Theorem 3.4 (`theorem: Ari implies every non trivial matrix`) | `Papers/arxiv_2401_06414/RegularAtomicity.lean` | `arithmetical_impliesReg_of_not_isTrivial`, `relMatrix_arithmetical_impliesReg_of_not_isTrivial`, `mcreg_arithmetical_least_nonTrivial` |
| Corollary 3.5 (7-way characterization of trivial matrices) | `Papers/arxiv_2401_06414/RegularAtomicity.lean` | `trivial_matrix_tfae`, `relMatrix_trivial_tfae` |
