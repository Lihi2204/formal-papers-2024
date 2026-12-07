# On Generators of $k$-PSD Closures of the Positive Semidefinite Cone (`arXiv:2405.01208`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three minor boundary-hypothesis omissions in the compiled LaTeX source (`main.tex`, `arXiv:2405.01208v1`) together with compiling Lean counterexamples on canonical carriers and the sharp amended statements formalized in Lean.

### 1. Missing Cardinality Bound $k \le n - 1$ in Lemma 8

- **Source location**: `main.tex`, Lemma 8 (Section 3.1.1, lines 308–312).
- **Note**: The compiled statement asks that $J_1, \ldots, J_k \subset [n]$ be pairwise distinct subsets of cardinality $|J_i| = n - 1$ and concludes that $\bigcap_{i=1}^k J_i \neq \emptyset$, omitting the upper bound $k \le n - 1$ (which is required in the proof at line 314 so that $J = [n] \setminus \{j_1, \ldots, j_k\}$ satisfies $|J| \ge 1$).
- **Counterexample (`Papers/arxiv_2405_01208/ErrataCounterexamples.lean`)**: `Papers.arxiv_2405_01208.lemma6_missing_card_bound_counterexample` exhibits on `[2]` (`Fin 2`, $n = 2$) the family $\mathcal{F} = \{\{2\}, \{1\}\}$ (`{{1}, {0}}` in $0$-based `Fin 2`) of $k = 2$ pairwise distinct subsets of cardinality $1 = n - 1$ whose intersection is empty.
- **Amended formalization (`Papers/arxiv_2405_01208/Preliminaries.lean`)**: `Papers.arxiv_2405_01208.inter_compl_singleton_nonempty` includes the explicit hypothesis `ℱ.card < n` ($k \le n - 1$) and proves $\bigcap_{J \in \mathcal{F}} J \neq \emptyset$.

### 2. Rank-$0$ Principal Submatrices in Theorem 1(2)

- **Source location**: `main.tex`, Theorem 1(2) (Section 2, line 202).
- **Note**: The compiled statement characterizes extreme rays $\mathbf{X}$ of $\mathcal{S}_+^{n,2}$ by the condition that *all $2 \times 2$ principal submatrices of $\mathbf{X}$ are rank-$1$ and positive semidefinite*. When $\mathbf{X}$ has zero diagonal entries (for instance, a rank-$1$ positive semidefinite matrix supported on a single coordinate), a $2 \times 2$ principal submatrix can be identically zero and hence have rank $0$ rather than rank $1$, while $\mathbf{X}$ still spans an extreme ray of $\mathcal{S}_+^{n,2}$.
- **Counterexample (`Papers/arxiv_2405_01208/ErrataCounterexamples.lean`)**: `Papers.arxiv_2405_01208.theorem1_part2_rank_zero_submatrix_counterexample` proves that $\mathbf{X} = \operatorname{diag}(0, 0, 1)$ (`diagUnitThree`) spans an extreme ray of $\mathcal{S}_+^{3,2}$ (`diagUnitThree_spansExtremeRay`), yet its $\{1, 2\}$ principal submatrix is $0$ (rank $0 \neq 1$).
- **Amended formalization (`Papers/arxiv_2405_01208/MainTheorems.lean`)**: `Papers.arxiv_2405_01208.spansExtremeRay_kPsdClosure_two_iff` establishes the exact equivalence with `X ≠ 0` and `(principalSubmatrix X.toMatrix s).rank ≤ 1` for all $2$-element subsets `s`, and `Papers.arxiv_2405_01208.spansExtremeRay_kPsdClosure_two_iff_rank_one_of_diag_ne_zero` recovers the literal rank-$1$ equivalence under the natural hypothesis `∀ i, X.toMatrix i i ≠ 0`.

### 3. Rank-$0$ Principal Submatrices and Ambient Rank-$1$ Clause in Theorem 1(3)(a)

- **Source location**: `main.tex`, Theorem 1(3) (Section 2, lines 203–208).
- **Note**: In the compiled text, clauses (a) and (b) of Theorem 1(3) are indented under "all $(n - 1) \times (n - 1)$ principal submatrices of $\mathbf{X}$ are positive semidefinite and (a) either rank-$1$, (b) or rank-$(n - 2)$ such that $\det(\mathbf{X}) < 0$." For an extreme ray $\mathbf{X}$ of $\mathcal{S}_+^{n,n-1}$ of global rank $1$, a rank-$1$ matrix with zero rows/columns can have an $(n - 1) \times (n - 1)$ principal submatrix of rank $0$ rather than rank $1$ (so clause (a) characterizes global rank $\operatorname{rank}(\mathbf{X}) = 1$, or requires nonzero diagonal entries if phrased in terms of $(n - 1) \times (n - 1)$ principal submatrices).
- **Counterexample (`Papers/arxiv_2405_01208/ErrataCounterexamples.lean`)**: `Papers.arxiv_2405_01208.theorem1_part3_rank_zero_submatrix_counterexample` proves that for $n = 3$ ($n - 1 = 2$), $\mathbf{X} = \operatorname{diag}(0, 0, 1)$ (`diagUnitThree`) spans an extreme ray of $\mathcal{S}_+^{3,2}$, whereas its $\{1, 2\}$ principal submatrix has rank $0 \neq 1$ and $\det(\mathbf{X}) = 0 \not< 0$.
- **Amended formalization (`Papers/arxiv_2405_01208/MainTheorems.lean`)**: `Papers.arxiv_2405_01208.spansExtremeRay_kPsdClosure_pred_iff` states clause (a) sharply via `X.toMatrix.rank = 1`, and `Papers.arxiv_2405_01208.spansExtremeRay_kPsdClosure_pred_iff_of_diag_ne_zero` recovers the literal submatrix-rank equivalence under `∀ i, X.toMatrix i i ≠ 0`.

## Source & Attribution

- **Title**: *On generators of $k$-PSD closures of the positive semidefinite cone*
- **Author(s)**: Avinash Bhardwaj, Vishnu Narayanan, Abhishek Pathapati
- **Copyright**: Copyright © 2024 Avinash Bhardwaj, Vishnu Narayanan, Abhishek Pathapati (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.01208 (`arXiv:2405.01208v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

This Lean 4 formalization covers every compiled definition, lemma, proposition, theorem, and corollary of Avinash Bhardwaj, Vishnu Narayanan, and Abhishek Pathapati, *"On generators of $k$-PSD closures of the positive semidefinite cone"* (`arXiv:2405.01208v1`, `main.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2405_01208`:

- **Canonical carriers**: The $k$-PSD closure $\mathcal{S}_+^{n,k}$ (`kPsdClosure n k`) is formalized as a `ProperCone ℝ (Matrix.SymmFrobenius (Fin n))` containing `ProperCone.psdCone (Fin n)`. Extreme rays are defined via one-dimensional pointed-cone faces (`PointedCone.IsFaceOf`), and support graphs $G_M$ are defined on `SimpleGraph (Fin n)`.
- **Cited classification result proved unconditionally**: Corollary 3 invokes the diagonal-congruence classification of non-singular locally singular (NLS) matrices to $G(n, k)$ due to Blekherman et al. (2022, Theorem 2.4). Both the diagonal-congruence classification (`isNLSMatrix_exists_diag_congr_blekhermanMatrix`) and Corollary 3 (`isNLSMatrix_spansExtremeRay`) are proved from first principles under standard Lean axioms.
- **Compiled-source statement clarifications**: Three minor boundary-hypothesis omissions in the compiled preprint (the cardinality bound $k \le n - 1$ in Lemma 8, and rank-$0$ principal submatrices in Theorem 1(2) and Theorem 1(3)(a)) are documented with compiling counterexamples on canonical carriers in `## Formalization Notes` and `Papers/arxiv_2405_01208/ErrataCounterexamples.lean`, alongside sharp amended theorems in `Preliminaries.lean` and `MainTheorems.lean`.

## Module & Source Correspondence

| Module | Source items (`main.tex`, compiled numbering) | Main Lean declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2405_01208.lean` | Root re-export module | Re-exports all seven modules below |
| `Papers/arxiv_2405_01208/Defs.lean` | Definition 1 ($k$-PSD closure, line 187), Theorem 1 setup (line 199), Corollary 2 setup ($G(n,k)$, line 211), Definition 2 (NLS matrix, line 216), Lemma 12 graph $G_M$ (line 762) | `kPsdClosure`, `SpansExtremeRay`, `blekhermanMatrix`, `IsNLSMatrix`, `supportGraph`, `congrDiag` |
| `Papers/arxiv_2405_01208/ErrataCounterexamples.lean` | Lemma 8 (line 308), Theorem 1(2) (line 202), Theorem 1(3)(a) (lines 203–208) | `lemma6_missing_card_bound_counterexample`, `diagUnitThree_spansExtremeRay`, `theorem1_part2_rank_zero_submatrix_counterexample`, `theorem1_part3_rank_zero_submatrix_counterexample` |
| `Papers/arxiv_2405_01208/Preliminaries.lean` | Section 3.1.1: Lemma 4 (line 234), Lemma 5 (line 237), Lemma 6 (line 265), Lemma 7 (line 305), Lemma 8 (line 308) | `det_add_vecMulVec`, `principalSubmatrix_rank_le`, `det_eq_mul_det_compl_sub_dotProduct_adjugate`, `rank_adjugate_eq_one_of_rank_eq_pred`, `exists_vecMulVec_eq_adjugate_of_posSemidef`, `adjugate_posSemidef_of_posSemidef`, `inter_compl_singleton_nonempty`, `posSemidef_rank_one_add_eq_smul` |
| `Papers/arxiv_2405_01208/CorankOneStructure.lean` | Section 4.4: Proposition 9 (line 390), Proposition 10 (line 514), Proposition 11 (line 662), Lemma 12 (line 762), sufficiency of Theorem 1(3)(b) (lines 787–877) | `not_spansExtremeRay_of_exists_principalSubmatrix_rank_lt`, `not_spansExtremeRay_of_exists_principalSubmatrix_fullRank`, `exists_linearIndependent_nullVecs_of_add_eq`, `supportGraph_connected_of_det_neg`, `spansExtremeRay_kPsdClosure_pred_of_corank_one_det_neg` |
| `Papers/arxiv_2405_01208/MainTheorems.lean` | Section 2 & Sections 4.2–4.4: Theorem 1(1) (line 201), Theorem 1(2) (line 202), Theorem 1(3) (lines 203–208), Corollary 13 (line 879), Corollary 2 (line 211) | `spansExtremeRay_kPsdClosure_of_forall_rank_one`, `spansExtremeRay_kPsdClosure_two_iff`, `spansExtremeRay_kPsdClosure_two_iff_rank_one_of_diag_ne_zero`, `spansExtremeRay_kPsdClosure_pred_iff`, `spansExtremeRay_kPsdClosure_pred_iff_of_diag_ne_zero`, `blekhermanMatrix_pred_spansExtremeRay`, `blekhermanMatrix_spansExtremeRay` |
| `Papers/arxiv_2405_01208/SchurComplementReduction.lean` | Schur-complement reduction and $k = 3$ base case for NLS matrices (Blekherman et al. 2022, Theorem 2.4) | `schurComplementZeroRaw`, `det_blekherman_pred_add_vecMulVec`, `abs_offDiag_lt_one_of_nls`, `nls_diag_one_base_three` |
| `Papers/arxiv_2405_01208/NLSMatrices.lean` | Definition 2 (line 216), Blekherman et al. (2022, Theorem 2.4, line 219), Corollary 3 (line 221) | `isNLSMatrix_exists_diag_congr_blekhermanMatrix`, `isNLSMatrix_spansExtremeRay`, `blekhermanMatrix_five_three_isNLSMatrix`, `blekhermanMatrix_five_three_spansExtremeRay`, `blekhermanMatrix_three_two_mem_sdiff_psdCone` |
