# Generalized Inverse Preservers of Hadamard Circulant Majorization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of C. C. Hsu, P. R. Raickwade, and K. C. Sivakumar, *Generalized Inverse Preservers of Hadamard Circulant Majorization* (`arXiv:2412.04519v1`).

## Source & Attribution

- **Title**: *Generalized Inverse Preservers of Hadamard Circulant Majorization*
- **Authors**: C. C. Hsu, P. R. Raickwade, K. C. Sivakumar
- **Copyright**: Public-domain dedication under CC0 1.0 Universal (no copyright asserted by the authors)
- **Source**: <https://arxiv.org/abs/2412.04519> (`arXiv:2412.04519v1`)
- **Source Paper License**: CC0 1.0 Universal (Public Domain Dedication), <https://creativecommons.org/publicdomain/zero/1.0/> (legalcode: <https://creativecommons.org/publicdomain/zero/1.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see Section 4(b) of CC0 1.0 Universal, <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2412_04519.lean`, `Papers/arxiv_2412_04519/*.lean`, and `README.md`) is an AI-generated adaptation translating and proving the definitions, examples, propositions, theorems, and corollaries of the preprint in Lean 4; no endorsement by or affiliation with the original authors is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, remarks, and concrete $3 \times 3$ matrix examples in `arXiv:2412.04519v1` are formalized inside `namespace Papers.arxiv_2412_04519` on canonical `Matrix (Fin n) (Fin n) ℝ`, `Matrix.hadamard`, `doublyStochastic`, `LinearMap.moorePenroseInverse`, and `drazinInverse` carriers, and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure & Source Correspondence

| Module | Paper Items Formalized | Key Lean Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2412_04519/Defs.lean) | Section 1 definitions ($C$, $C_j$, $\sigma_j$, $\mathscr{C}_n$, $\prec_H$, $\prec_{HC}$, preservers) and inner-product symmetry $\langle C \odot X, Y \rangle = \langle X, C \odot Y \rangle$ | `circulantShiftMatrix`, `circulantPerm`, `circulantPermMatrix`, `circulantDoublyStochastic`, `HadamardMajorizedBy`, `HadamardCirculantMajorizedBy`, `PreservesHadamardMajorization`, `PreservesHadamardCirculantMajorization`, `inner_hadamard_left` |
| [`CirculantPreservers.lean`](Papers/arxiv_2412_04519/CirculantPreservers.lean) | Theorem 1.1, Lemma 1.2, Theorem 1.3, Lemma 2.1, Lemma 2.2, Lemma 2.3 | `hadamard_single_eq_zero_of_preservesHadamardMajorization`, `exists_perm_hadamard_circulantPermMatrix_single_eq`, `preservesHadamardCirculantMajorization_iff_forall_exists_circulantDoublyStochastic`, `hadamard_circulantPermMatrix_eq_zero_of_eq`, `exists_perm_apply_hadamard_circulantPermMatrix`, `hadamard_mem_ker_of_preservesHadamardCirculantMajorization`, `hadamard_mem_range_of_preservesHadamardCirculantMajorization`, `hadamard_mem_ker_orthogonal_of_preservesHadamardCirculantMajorization`, `hadamard_mem_range_orthogonal_of_preservesHadamardCirculantMajorization` |
| [`GeneralizedInverses.lean`](Papers/arxiv_2412_04519/GeneralizedInverses.lean) | Proposition 1.6, Definition 1.7, Proposition 1.8, Theorem 1.9, Theorem 2.5, Theorem 2.6, Corollary 2.7, Theorem 2.9, Remark 2.10 | `eq_frobeniusMoorePenrose_iff`, `drazinIndex_eq_natFind_finrank_range`, `eq_drazinInverse_iff`, `PreservesHadamardCirculantMajorization.symm_of_bijective`, `PreservesHadamardCirculantMajorization.frobeniusAdjoint`, `PreservesHadamardCirculantMajorization.drazinInverse`, `PreservesHadamardCirculantMajorization.groupInverse`, `PreservesHadamardCirculantMajorization.frobeniusMoorePenrose`, `PreservesHadamardCirculantMajorization.frobeniusMoorePenrose_via_adjoint` |
| [`Examples.lean`](Papers/arxiv_2412_04519/Examples.lean) | Example 1.4, Example 1.5, Example 2.4, Example 2.8, Example 2.11 | `example1_4Op`, `example1_5Op`, `example2_4Op`, `example2_8GroupInvOp`, `example2_11Op`, `example2_11MoorePenroseOp` |
