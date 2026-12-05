# Binary Triorthogonal and CSS-T Codes for Quantum Error Correction

Lean 4 formalization of `arXiv:2408.02916v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with all paper-specific declarations placed in
`namespace Papers.arxiv_2408_02916`.

## Source & Attribution

- **Title**: *Binary Triorthogonal and CSS-T Codes for Quantum Error Correction*
- **Author(s)**: Eduardo Camps-Moreno, Hiram H. López, Gretchen L. Matthews, Diego Ruano, Rodrigo San-José, Ivan Soprunov
- **Copyright**: Copyright © 2024 Eduardo Camps-Moreno, Hiram H. López, Gretchen L. Matthews, Diego Ruano, Rodrigo San-José, Ivan Soprunov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.02916 (`arXiv:2408.02916v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

The following compiled statements in `Allerton.tex` (`arXiv:2408.02916v1`) are false as literally stated on well-posed binary coding-theoretic definitions and are formally refuted under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv_2408_02916/PropagationPoset.lean`:

- **Theorem 3.18(1) (`Allerton.tex:511`)** — `Papers.arxiv_2408_02916.not_isMin_of_finrank_eq_one_of_isEven` and `Papers.arxiv_2408_02916.not_isEven_of_isMin_pos_triorthogonalCode` (with concrete finite witnesses `Papers.arxiv_2408_02916.counterexample_minimal_even_not_min` and `Papers.arxiv_2408_02916.counterexample_minimal_odd_in_pos`).
- **Theorem 3.18(2) (`Allerton.tex:512-513`)** — `Papers.arxiv_2408_02916.not_isMax_of_euclideanDual_schurSquare_eq_hull` (with `[11, 5]_2` witness `Papers.arxiv_2408_02916.counterexample_max_triorthogonal_not_sufficient`).
- **Corollary 3.19 (`Allerton.tex:532-534`)** — `Papers.arxiv_2408_02916.not_isMax_of_euclideanDual_schurSquare_eq_hull` (with `[11, 5]_2` witness `Papers.arxiv_2408_02916.counterexample_max_triorthogonal_not_sufficient`, showing $\mathbf{1} \in C^{\star 2}$ does not rule out $C < \mathbb{F}_2^{11}$ with $\mathrm{Hull}(C) = \mathrm{Hull}(\mathbb{F}_2^{11}) = \{0\}$).

All other compiled results in Section 3—including the concluding CSS-T second-component maximality Corollary 3.20 (`Allerton.tex:542-544`, formalized in full as `Papers.arxiv_2408_02916.triorthogonalCSSTPair_isMaxSecond`)—are logically independent of the refuted claims and are formalized in full, alongside the sharp characterizations `isMin_triorthogonalCode_iff`, `isMin_pos_triorthogonalCode_iff`, `euclideanDual_schurSquare_eq_hull_of_isMax`, `rowExtension_maximal_iff_euclideanDual_schurSquare_eq_hull`, `rowExtension_strict_hull_of_one_mem_schurSquare`, and `no_single_step_extension_without_hull_change_of_one_mem_schurSquare`.

## Formalization Notes

The following discrepancies between literal compiled statements in `Allerton.tex` (`arXiv:2408.02916v1`) and the mathematical proofs / coding-theoretic definitions were identified and formalized on the same shared carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Row-block permutations in Theorem 3.9 (`Allerton.tex:367-377`)**:
   - **Compiled statement**: For a triorthogonal matrix $G = \binom{G_1}{G_0}$ with $G_1 \in \mathbb{F}_2^{k_1 \times n}$ of odd-weight rows and $G_0 \in \mathbb{F}_2^{k_0 \times n}$ of even-weight rows, and a nonsingular matrix $M \in \mathbb{F}_2^{(k_0 + k_1) \times (k_0 + k_1)}$, $MG$ is triorthogonal if and only if $M = \begin{pmatrix} P & M_2 \\ 0 & M_4 \end{pmatrix}$ with $P$ a permutation matrix and $M_4$ nonsingular.
   - **Discrepancy & formalized resolution**: Because `IsTriorthogonalMatrix` is invariant under arbitrary row permutations (Remark 3.2), multiplying $G$ by a permutation matrix $M$ that swaps an odd-weight row of $G_1$ with an even-weight row of $G_0$ yields a triorthogonal matrix $MG$ while violating $M_{2, 1} = 0$ (as noted at `Allerton.tex:403`, "permuting rows if necessary"). In `Papers/arxiv_2408_02916/MatrixForm.lean`, `Papers.arxiv_2408_02916.counterexample_matrix_form_without_row_perm` and `Papers.arxiv_2408_02916.not_forall_isTriorthogonalMatrix_mul_blockUpper` construct and prove the explicit $n = 4, k_1 = 2, k_0 = 1$ disproof under all standing hypotheses, while `Papers.arxiv_2408_02916.isTriorthogonalMatrix_mul_iff_blockPreserving` and `Papers.arxiv_2408_02916.isTriorthogonalMatrix_mul_iff_exists_rowPerm` prove both sharp equivalences.

2. **Exact CSS distance vs. CSS-T distance lower bound in Corollary 3.15 (`Allerton.tex:482-487`; see also `Allerton.tex:238`)**:
   - **Compiled statement**: If $C$ is a binary triorthogonal code, $v \in (C^{\star 2})^\perp$ has odd weight, $C' = C + \langle v\rangle$, and $Q = Q(C, \mathrm{Hull}(C))$ is an $[[n, k, d]]$ quantum code, then $Q' = Q(C', \mathrm{Hull}(C'))$ is an $[[n, k + 1, d]]$ quantum triorthogonal code.
   - **Discrepancy & formalized resolution**: Extending $C$ by $v$ preserves $\mathrm{Hull}(C)$ and therefore preserves the CSS-T minimum-distance lower bound $d(C + C^\perp) = d(\mathrm{Hull}(C)^\perp)$ from Corollary 3.11, whereas the exact CSS distance $d(Q) = \min(d(C \setminus \mathrm{Hull}(C)), d(\mathrm{Hull}(C)^\perp \setminus C^\perp))$ satisfies $d(Q') \le d(Q)$ and can strictly drop when $\mathrm{wt}(v) < d(Q)$. In `Papers/arxiv_2408_02916/PropagationPoset.lean`, `Papers.arxiv_2408_02916.counterexample_propagation_odd_cssDist_drop` and `Papers.arxiv_2408_02916.not_forall_propagation_odd_preserves_cssDist` prove the `[[16, 1, 3]] -> [[16, 2, 1]]` disproof (`wt(v) = 1`), and `Papers.arxiv_2408_02916.corollary_propagation_odd` / `Papers.arxiv_2408_02916.corollary_propagation_odd_css` prove the exact dimension doubling, CSS-T lower-bound invariance, and $d_\infty(Q') \le d_\infty(Q)$.

3. **Minimal elements of the triorthogonal poset $\mathcal{T}$ in Theorem 3.18(1) (`Allerton.tex:511`)**:
   - **Compiled statement**: $C$ is a minimal element of $\mathcal{T}$ if and only if $C$ is a one-dimensional even code.
   - **Discrepancy & formalized resolution**: Under Definition 3.17 ($C \le C' \iff C \subseteq C' \text{ and } \mathrm{Hull}(C) \subseteq \mathrm{Hull}(C')$), $\{0\}$ is a $0$-dimensional triorthogonal code below every $C \in \mathcal{T}$, and among nonzero triorthogonal codes ($\dim C \ge 1$) every $1$-dimensional code—even or odd—is minimal. In `Papers/arxiv_2408_02916/PropagationPoset.lean`, `Papers.arxiv_2408_02916.counterexample_minimal_even_not_min`, `Papers.arxiv_2408_02916.not_isMin_of_finrank_eq_one_of_isEven`, `Papers.arxiv_2408_02916.isMin_triorthogonalCode_iff`, `Papers.arxiv_2408_02916.counterexample_minimal_odd_in_pos`, `Papers.arxiv_2408_02916.not_isEven_of_isMin_pos_triorthogonalCode`, and `Papers.arxiv_2408_02916.isMin_pos_triorthogonalCode_iff` establish the counterexamples, disproofs, and sharp characterizations.

4. **Maximal elements of $\mathcal{T}$ and hull-preserving extensions in Theorem 3.18(2) and Corollary 3.19 (`Allerton.tex:512-514`, `Allerton.tex:532-537`)**:
   - **Compiled statements**: Theorem 3.18(2) states that $C$ is a maximal element of $\mathcal{T}$ if and only if $(C^{\star 2})^\perp = \mathrm{Hull}(C)$; Corollary 3.19 states that if $\mathbf{1} \in C^{\star 2}$, then $C$ cannot be extended to another triorthogonal code without modifying the hull.
   - **Discrepancy & formalized resolution**: Both arguments characterize single-row extensions $\binom{G}{v}$ of a triorthogonal generator matrix $G$ of $C$ ($v \in (C^{\star 2})^\perp$), whereas in $\mathcal{T}$ an inclusion $C \subsetneq D$ with $\mathrm{Hull}(C) \subseteq \mathrm{Hull}(D)$ need not extend a fixed triorthogonal basis of $C$. In `Papers/arxiv_2408_02916/PropagationPoset.lean`, `Papers.arxiv_2408_02916.counterexample_max_triorthogonal_not_sufficient` and `Papers.arxiv_2408_02916.not_isMax_of_euclideanDual_schurSquare_eq_hull` prove the `[11, 5]_2` disproof $C < \mathbb{F}_2^{11}$ with $\mathrm{Hull}(C) = \{0\} = \mathrm{Hull}(\mathbb{F}_2^{11})$ and $C^{\star 2} = \mathbb{F}_2^{11}$ (so $\mathbf{1} \in C^{\star 2}$ and $(C^{\star 2})^\perp = \mathrm{Hull}(C)$), alongside the forward poset implication `Papers.arxiv_2408_02916.euclideanDual_schurSquare_eq_hull_of_isMax` and exact single-row extension characterizations `Papers.arxiv_2408_02916.rowExtension_maximal_iff_euclideanDual_schurSquare_eq_hull`, `Papers.arxiv_2408_02916.rowExtension_strict_hull_of_one_mem_schurSquare`, and `Papers.arxiv_2408_02916.no_single_step_extension_without_hull_change_of_one_mem_schurSquare`.

## Mathematical Scope

All sound definitions, lemmas, propositions, examples, remarks, and theorems (and the sharp
versions of repaired claims) in compiled `Allerton.tex`
(`arXiv:2408.02916v1`) are formalized and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero external axioms or unproved hypotheses, while the
literal false statements listed under `## Refuted Key Results` above are explicitly refuted under
all standing hypotheses. Where compiled statements in `arXiv:2408.02916v1` admit edge-case or
formulation discrepancies (detailed under `## Formalization Notes` above), both the sharp
mathematical statements intended by the proofs and concrete counterexamples / disproofs to the
unqualified literal readings are formalized on the same shared coding-theoretic carriers.

### Shared Foundations

* `PaperLib/InformationTheory/Coding/SchurProduct/RelativeHull.lean`: relative Euclidean hulls
  `Submodule.relativeHull`, field-level identities for `Submodule.hull` (building on
  `PaperLib/InformationTheory/Coding/SmallHull.lean`), Schur powers `Submodule.schurPow`
  (building on `PaperLib/InformationTheory/Coding/SchurProductExt.lean`), and binary
  properties `C ≤ C.schurSquare` and `(1 : ι → ZMod 2) ∈ D ↔ BinaryCode.IsEven D.euclideanDual`.
* `PaperLib/InformationTheory/Coding/CSSCode/CSST.lean`: extended-natural Hamming minimum
  distance `Set.hammingMinDistENat`, unitary multi-qubit Pauli operators `QuantumCoding.pauliXOn`
  and `QuantumCoding.pauliZOn` on the complex Hilbert space `EuclideanSpace ℂ (ι → ZMod 2)`, the CSS
  stabilizer subspace `QuantumCoding.cssStabilizerCode` of complex dimension
  `2 ^ (dim C₁ - dim C₂)`, exact support-weight CSS distances `cssDistENat` and `cssDist`, and
  binary CSS-T pairs `QuantumCoding.IsCSSTPair` and their poset `QuantumCoding.CSSTPair`.

### Paper Modules (`Papers/arxiv_2408_02916/`)

* `Papers/arxiv_2408_02916/Triorthogonal.lean`:
  * Proposition 2.1: `prop_CSST_params_enat` and `prop_CSST_params`.
  * Definition 3.1, Remark 3.2, and Equation (3.1):
    `IsTriorthogonalMatrix`, `IsTriorthogonalCode`, `isTriorthogonalCode_iff_exists_generatorMatrix`,
    `IsTriorthogonalMatrix.generatedBy_evenRows_eq_hull`, `IsSplitTriorthogonalGenerator`, and
    `IsTriorthogonalCode.exists_splitGenerator`.
  * Proposition 3.3, Example 3.4, Definition 3.5 (Quantum Triorthogonal Code), and Remark 3.6:
    `IsTriorthogonalCode.schurSquare_le_sup_euclideanDual`,
    `IsTriorthogonalCode.isCSSTPair_hull`, `exampleNotTriorthogonalCode`,
    `exampleNotTriorthogonalCode_submodules`, `exampleNotTriorthogonalCode_schurSquare_eq`,
    `not_isTriorthogonalCode_exampleNotTriorthogonalCode`, `triorthogonalCSSTPair`,
    `quantumTriorthogonalCode`, and `IsTriorthogonalCode.relativeHull_schurSquare_eq_hull`.
* `Papers/arxiv_2408_02916/MatrixForm.lean`:
  * Lemmas 3.7 and 3.8:
    `triorthogonal_mul_transpose_eq_fromBlocks` and
    `isPermMatrix_of_isUnit_of_isTriorthogonal`.
  * Theorem 3.9: `isTriorthogonalMatrix_blockUpper_mul`,
    `isTriorthogonalMatrix_mul_iff_blockPreserving`,
    `isTriorthogonalMatrix_mul_iff_exists_rowPerm`,
    `counterexample_matrix_form_without_row_perm`, and
    `not_forall_isTriorthogonalMatrix_mul_blockUpper`.
  * Remark 3.10, Uniqueness Modulo Hull, Corollary 3.11, and Remark 3.12:
    `exists_not_isTriorthogonalMatrix_generator`, `triorthogonal_oddRows_unique_mod_hull`,
    `triorthogonal_oddRows_unique_mod_hull_equiv`, `quantumTriorthogonalCode_parameters_enat`,
    `quantumTriorthogonalCode_parameters`, `quantumTriorthogonalCode_stabilizers`, and
    `quantumTriorthogonalCode_eq_of_isGeneratorMatrix`.
* `Papers/arxiv_2408_02916/PropagationPoset.lean`:
  * Proposition 3.13 and Theorem 3.14:
    `exists_triorthogonal_subcode_finrank_sub_one`, `isTriorthogonalCode_sup_singleton`,
    `hull_sup_singleton_of_odd`, and `hull_sup_singleton_of_even`.
  * Corollary 3.15 and Remark 3.16:
    `corollary_propagation_odd`, `counterexample_propagation_odd_cssDist_drop`,
    `not_forall_propagation_odd_preserves_cssDist`, and `remark_propagation_even`.
  * Definition 3.17 (Triorthogonal Poset), Theorem 3.18 (Minimal/Maximal Elements), and Corollaries 3.19 and 3.20:
    `TriorthogonalCode`, `instPartialOrderTriorthogonalCode`, `isMin_triorthogonalCode_iff`,
    `counterexample_minimal_even_not_min`, `not_isMin_of_finrank_eq_one_of_isEven`,
    `isMin_pos_triorthogonalCode_iff`, `counterexample_minimal_odd_in_pos`,
    `not_isEven_of_isMin_pos_triorthogonalCode`, `euclideanDual_schurSquare_eq_hull_of_isMax`,
    `isTriorthogonalMatrix_extendRow_iff_mem_euclideanDual_schurSquare`,
    `rowExtension_maximal_iff_euclideanDual_schurSquare_eq_hull`,
    `counterexample_max_triorthogonal_not_sufficient`,
    `not_isMax_of_euclideanDual_schurSquare_eq_hull`,
    `single_step_extension_strict_hull_of_one_mem_schurSquare`,
    `rowExtension_strict_hull_of_one_mem_schurSquare`,
    `no_single_step_extension_without_hull_change_of_one_mem_schurSquare`, and
    `triorthogonalCSSTPair_isMaxSecond`.
