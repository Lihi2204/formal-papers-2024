# Eigenbasis for a Weighted Adjacency Matrix Associated with the Projective Geometry $B_q(n)$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Murali K. Srinivasan, *Eigenbasis for a weighted adjacency matrix associated with the projective geometry $B_q(n)$* (`arXiv:2407.17796v1`, 2024).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Eigenbasis for a weighted adjacency matrix associated with the projective geometry $B_q(n)$*
- **Author(s)**: Murali K. Srinivasan
- **Copyright**: Copyright © 2024 Murali K. Srinivasan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.17796 (`arXiv:2407.17796v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, and remarks of Sections 1–4 of `arXiv:2407.17796v1` (every formalizable statement in the compiled manuscript prior to `\end{document}`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations are encapsulated inside `namespace Papers.arxiv_2407_17796` and stated over an arbitrary finite field `F` (`[Field F] [Fintype F]`, with $q = \mathrm{Fintype.card}\,F$) and real parameter $\varphi > 0$.

## Main Formalized Results

| Paper Reference (`arXiv:2407.17796v1`) | Lean Declaration (`Papers.arxiv_2407_17796.*`) | Mathematical Statement |
|:--- |:--- |:--- |
| Section 1, $\|B_q(n, k)\| = \binom{n}{k}_q$, $\|B_q(n)\| = G_q(n)$ | `card_projGeomLevel_eq_qBinom`, `card_submodule_eq_galoisNumber` | Exact subspace counts in $\mathbb{F}_q^n$ |
| Eq. (3), Goldman–Rota recurrence | `galoisNumber_recurrence` | $G_q(n+1) = 2G_q(n) + (q^n - 1)G_q(n-1)$ ($n \ge 1$) |
| Eq. (4), three-term $q$-binomial recurrence | `qBinom_recurrence_nsw` | $\binom{n+1}{k}_q = \binom{n}{k}_q + \binom{n}{k-1}_q + (q^n - 1)\binom{n-1}{k-1}_q$ |
| Section 1, $\|\mathcal{N}_q(n)\|$, $\|\mathcal{E}_q(n, k)\|$, $\|\mathcal{E}_q(n)\|$ | `card_nontrivialChar_eq`, `card_eigenIndexLevel_eq_qBinom`, `card_eigenIndex_eq_galoisNumber` | Cardinalities $q^n - 1$, $\binom{n}{k}_q$, and $G_q(n)$ |
| Eq. (6) & normalization | `kempWeight`, `kempInner`, `sum_kempWeight_eq_one` | Kemp's weight $\pi(X)$, inner product $\langle u, v \rangle_\pi$, and $\sum_{X \in B_q(n)} \pi(X) = 1$ |
| Theorem 1.1 | `isDiagonalizable_weightedAdjMatrix`, `finrank_eigenspaceA_eq_qBinom` | $A_n$ is diagonalizable with eigenvalues $\frac{\varphi q^{n-k} - q^k}{q-1}$ and multiplicities $\binom{n}{k}_q$ |
| Theorem 1.2 | `dualAdjOp_eigenspaceA_le` | $A_n^*(E_n(k)) \subseteq E_n(k-1) \oplus E_n(k) \oplus E_n(k+1)$ for $0 \le k \le n$ |
| Theorem 1.3 (i)–(iii) | `adjOp_eigenVec`, `linearIndependent_eigenVec`, `span_eigenVec`, `basis_eigenVec`, `kempInner_eigenVec_eq_zero` | Explicit recursive eigenbasis $\{v_\alpha \mid \alpha \in \mathcal{E}_q(n)\}$, eigenvalues, and pairwise $\pi$-orthogonality |
| Lemma 2.1 | `isSymm_symmDiagMatrix_mul_weightedAdjReal_mul_inv`, `kempInner_adjOp_left` | Symmetry of $D_n A_n D_n^{-1}$ and $\pi$-self-adjointness of $\mathcal{A}_n$ |
| Lemma 2.2 | `finrank_intersectHyperplane`, `embedSubspace_le_iff_liftHat_le`, `partial_cover_iff`, `card_partialEquivClass` | Hyperplane intersection dimensions, lifting $\widehat{Z}$, covering relations, and $\lvert[X]\rvert = q^{n+1-k}$ |
| Lemma 2.3 | `orbit_partialSubspace_eq_equivClass`, `biregular_cover_partialEquivClass`, `partialStab_mono` | Unipotent orbits $[X]$, $(q, 1)$-biregular covering graphs, and stabilizer monotonicity |
| Eq. (12), $\theta_n : \mathbb{C}[B_q(n)] \simeq W(0)$ | `range_thetaOp` | Isomorphism $\theta_n$ onto the trivial isotypical component $W(0)$ |
| Theorem 2.4 & Remark 2.5 | `finrank_isotypicLevelSubmodule_one`, `finrank_isotypicLevelSubmodule_nontrivial`, `finrank_isotypicSubmodule_nontrivial` | Dimensions $\binom{n}{k-1}_q$, $\binom{n-1}{k-1}_q$, and $G_q(n-1)$ of isotypical components |
| Lemma 2.6 | `charProjOp_eq_zero_iff` | $p(\chi)(X) = 0 \iff \chi\rvert_{G_X}$ is nontrivial |
| Theorem 2.7 | `charProjOp_smul`, `linearIndependent_charProjOp_liftHat`, `span_charProjOp_liftHat`, `charProjOp_liftHat_mono` | Equivariance, explicit basis of $W(\chi, k)$, and covering monotonicity |
| Lemma 2.8 | `uniqueHyperplaneOfChar`, `uniqueHyperplaneOfChar_spec`, `card_char_with_uniqueHyperplane_eq` | Unique hyperplane $X(\chi) \in B_q(n, n-1)$ with $p(\chi)(\widehat{X(\chi)}) \ne 0$ and fiber count $q - 1$ |
| Theorem 3.1 | `range_charSubspaceMap`, `charSubspaceMap_upOp`, `charSubspaceMap_downOp` | Pair isomorphisms $\lambda(\chi) : (\mathbb{C}[B_q(X)], q U_X, D_X) \simeq (W(\chi), U_{n+1}, D_{n+1})$ |
| Section 3, Schubert normal form & Theorem 3.2 | `existsUnique_schubertNormalForm`, `schubertEquiv`, `schubertVecEquiv`, `charSubspaceMap_schubertVecEquiv_adjOp` | Unique Schubert normal form $M(X)$, canonical $\tau(X)$, $\mu(X)$, and $\lambda(\chi)\mu(X)$ intertwining $q\mathcal{A}_{n-1}$ with $\mathcal{A}_{n+1}$ |
| Lemma 3.3 | `adjOp_add_thetaOp_eigenvector`, `adjOp_sub_thetaOp_eigenvector` | Eigenvector lifting formulas $q^k v + \theta_n(v)$ and $\varphi q^{n-k} v - \theta_n(v)$ |

## Module Structure

- `Papers/arxiv_2407_17796.lean`: Root module re-exporting all 10 formalization modules.
- `Papers/arxiv_2407_17796/Defs.lean`: Core definitions ($B_q(n)$, $G_q(n)$, $A_n$, $A_n^*$, $D_n$, operators, Kemp distribution/inner product, $\mathcal{E}_q(n)$).
- `Papers/arxiv_2407_17796/Counting.lean`: Subspace cardinalities, Goldman–Rota recurrence, $\mathcal{E}_q(n, k)$ counting, and Kemp normalization.
- `Papers/arxiv_2407_17796/Decomp.lean`: Hyperplane decomposition, equivalence classes $[X]$, unipotent group $H(n+1, \mathbb{F}_q)$, and $\theta_n$.
- `Papers/arxiv_2407_17796/Isotypic.lean`: Character projections $p(\chi)$, isotypical components $W(\chi, k)$, and unique hyperplane $X(\chi)$.
- `Papers/arxiv_2407_17796/Schubert.lean`: Schubert normal form $M(X)$ and canonical isomorphisms $\tau(X)$ and $\mu(X)$.
- `Papers/arxiv_2407_17796/InductiveOps.lean`: Inductive relations for $\mathcal{A}_{n+1}$ on $\mathbb{C}[B_q(n)] \oplus W(0)$.
- `Papers/arxiv_2407_17796/CharPairs.lean`: Pair isomorphisms $\lambda(\chi)$ and $\lambda(\chi) \circ \mu(X(\chi))$.
- `Papers/arxiv_2407_17796/Eigenbasis.lean`: Recursive eigenbasis $v_\alpha$ and proof of Theorem 1.3(i)–(ii).
- `Papers/arxiv_2407_17796/Diagonalizable.lean`: Pairwise $\pi$-orthogonality (Theorem 1.3(iii)), diagonalizability, and multiplicities (Theorem 1.1).
- `Papers/arxiv_2407_17796/QPolynomial.lean`: Dual adjacency inductive relations and the $Q$-polynomial property (Theorem 1.2).
