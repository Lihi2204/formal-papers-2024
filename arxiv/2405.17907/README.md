# Biunits of Ternary Algebra of Hypermatrices (`arXiv:2405.17907v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Lean namespace**: `Papers.arxiv_2405_17907`
* **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Formalization Notes

All citations below refer to the compiled LaTeX source `Abramov_hypermatrices.tex` (`arXiv:2405.17907v1`).

---

### 1. Weight-$1$ Subspace Parametrization and Dimension (Section 3, unnumbered display, lines 403–423)

* **Source location**: Section 3 (*Invariants and irreducible representations*), unnumbered display (lines 403–423) and surrounding text (`Abramov_hypermatrices.tex`, lines 403–423):
  $$\mathfrak{T}^3_1 = \{T \in \mathfrak{T}^3 : T_{ijk} = \delta_{ij} T_k + \delta_{ik} T_j + \delta_{jk} T_i\}, \qquad \dim \mathfrak{T}^3_1 = 9, \qquad \mathfrak{T}^3 = \mathfrak{T}^3_1 \oplus \mathfrak{T}^3_{\mathrm{tr}}.$$
* **Note**: With a single vector $(T_1, T_2, T_3) \in \mathbb{C}^3$, the subspace `subspaceW1Single` has complex dimension $3$ rather than $9$, and its direct sum with the $18$-dimensional traceless subspace `subspaceTraceless` has dimension $21 < 27$, so it does not complement $\mathfrak{T}^3_{\mathrm{tr}}$ in $\mathfrak{T}^3$.
* **Lean counterexample**: `Papers.arxiv_2405_17907.weightOneSingleCounterexample` ($T_{ijk} = \delta_{ij}\delta_{k,0}$) satisfies `weightOneSingleCounterexample_not_mem_sup` and `not_isCompl_subspaceW1Single_traceless` (`Papers/arxiv_2405_17907/Subspaces.lean`, summarized in `erratum_weightOne_counterexample_and_repair` in `Papers/arxiv_2405_17907/Errata.lean`).
* **Sharp amended statement**: Using three independent vectors $u, v, w \in \mathbb{C}^3$, the subspace `subspaceW1` consisting of $T_{ijk} = \delta_{ij} u_k + \delta_{ik} v_j + \delta_{jk} w_i$ has dimension $9$ (`finrank_subspaceW1`) and satisfies $\mathfrak{T}^3 = \mathfrak{T}^3_1 \oplus \mathfrak{T}^3_{\mathrm{tr}}$ (`isCompl_subspaceW1_traceless`).

---

### 2. Classification of Generalized-Associative Ternary Hypermatrix Products (Section 1, Theorem 1)

* **Source location**: Section 1 (*Introduction*), Theorem 1 (`Abramov_hypermatrices.tex`, lines 183–236), stating that for $N$th-order complex hypermatrices there are only four triple products obeying generalized associativity.
* **Note**: The four listed formulas are index-contraction laws for third-order ($N = 3$) hypermatrices (for general order $N$, contracting $N - 1$ index pairs leaves $N$ free indices and yields $2^{N-1}$ oriented contraction patterns). Moreover, even for $N = 3$, generalized associativity alone holds for additional ternary operations unless one restricts to non-self-contracting connected contraction diagrams preserving the relative order of free indices.
* **Lean counterexample**: Entrywise Hadamard multiplication `Hypermatrix.hadamardTernaryProd` and argument-reversed contraction `Hypermatrix.diagramRev₁` both satisfy generalized associativity (`hadamardTernaryProd_counterexample`, `diagramRev₁_counterexample` in `PaperLib/Algebra/Semiheap/HypermatrixBiunit.lean`, summarized in `erratum_ternaryProducts_counterexample_and_repair`) without coinciding with any of the four canonical contraction products.
* **Sharp amended statement**: For $N = 3$, among admissible $9$-slot contraction diagrams (partitioning the $9$ tensor slots without self-contractions, with connected tensor graph and order-preserving free indices), the four canonical diagrams $D_1, D_2, D_3, D_4$ are the unique solutions up to wire orientation and relabeling (`Hypermatrix.ContractionDiagram.contractionDiagram_classification_diagrams`).

---

### 3. Determinant Transformation Law Under Unitary Congruence (Section 4, eq. (24))

* **Source location**: Section 4 (*The space of traceless $q$-cyclic hypermatrices*), eq. (24) (`\label{form:transformation rule}`, line 637) and the bullet list immediately following (`Abramov_hypermatrices.tex`, lines 637–646), stating that for any $5 \times 5$ unitary matrix $\mathtt{U} \in \mathrm{U}(5)$, the transformed tensor $\tilde K_{AB} = \mathtt{U}^C_A \mathtt{U}^D_B K_{CD}$ satisfies the unitary-invariant property $\det(\tilde K_{AB}) = \epsilon = e^{i\pi/3}$.
* **Note**: Because $\tilde K = \mathtt{U}^{\mathsf{T}} K \mathtt{U}$ is a congruence rather than a similarity transformation, $\det(\tilde K) = (\det \mathtt{U})^2 \det(K) = (\det \mathtt{U})^2 e^{i\pi/3}$, which differs from $e^{i\pi/3}$ whenever $(\det \mathtt{U})^2 \neq 1$.
* **Lean counterexample**: `Papers.arxiv_2405_17907.unitaryCounterexampleU` ($\mathtt{U}_0 = \mathrm{diag}(i, 1, 1, 1, 1) \in \mathrm{U}(5)$) satisfies `erratum_det_matK_counterexample` (`Papers/arxiv_2405_17907/Errata.lean`), giving $\det(\mathtt{U}_0^{\mathsf{T}} K \mathtt{U}_0) = -e^{i\pi/3} \neq e^{i\pi/3}$.
* **Sharp amended statement**: For any $\mathtt{U} \in \mathrm{U}(5)$, $\det(\mathtt{U}^{\mathsf{T}} K \mathtt{U}) = (\det \mathtt{U})^2 \det(K)$ (`matK_unitary_covariance`), so $\det(\mathtt{U}^{\mathsf{T}} K \mathtt{U}) = e^{i\pi/3}$ holds if and only if $(\det \mathtt{U})^2 = 1$ (`det_matK_unitary_congruence_iff` in `Papers/arxiv_2405_17907/Errata.lean`), and in particular for all $\mathtt{U} \in \mathrm{SU}(5)$ or $\mathtt{O}(5)$ (`matK_realOrthogonal_invariants`).

## Source & Attribution

* **Title**: *Biunits of ternary algebra of hypermatrices*
* **Author(s)**: Viktor Abramov (Institute of Mathematics and Statistics, University of Tartu)
* **Copyright**: Copyright © 2024 Viktor Abramov (retained by the author under CC BY 4.0)
* **Source**: <https://arxiv.org/abs/2405.17907> (`arXiv:2405.17907v1`, `math.RA`, 2024-05-28)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
* **Disclaimer of Warranties**: The original work is provided by the licensor without warranties of any kind (see Section 5 of CC BY 4.0 at <https://creativecommons.org/licenses/by/4.0/legalcode>).
* **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2405_17907.lean`, `Papers/arxiv_2405_17907/**/*.lean`, and `README.md`) is an AI-generated adapted work translating and formalizing the definitions, constructions, statements, and proofs of the preprint into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

This formalization covers all mathematical definitions, constructions, intermediate calculations, and theorems in Sections 1–5 of `arXiv:2405.17907v1`:

1. **Ternary Pauli exclusion principle & semiheaps of hypermatrices (Sections 1–2)**:
   * Ternary Pauli principle $\Psi_{\varrho\varrho\varrho} = 0$ on three-state superpositions, equivalence with vanishing on all $S_3$-permutations, totally skew-symmetric vs. cyclic / $q$-cyclic / $\bar q$-cyclic solutions.
   * Semiheaps, heaps, left/right/two-sided biunits, ternary algebras, and the four generalized-associative third-order hypermatrix contraction products $\odot_1, \odot_2, \odot_3, \odot_4$ (including $\diamond = \odot_3$ and the fish product $\bullet = \odot_4$), together with the $9$-slot contraction-diagram classification theorem (`PaperLib/Algebra/Semiheap/`).
   * Tensor representation of $\mathrm{SO}(3)$ on the $27$-dimensional space $\mathfrak{T}^3$, equivariance of ternary hypermatrix products, and $i$-/$j$-/$k$-direction slice matrices.
2. **$\mathrm{SO}(3)$-invariants, weight decomposition & irreducibility (Section 3)**:
   * Linear invariant $I = \epsilon_{ijk} T_{ijk}$, invariant Hermitian metric $h(T, U) = T_{ijk}\overline{U}_{ijk}$, and all $22$ quadratic $\mathrm{SO}(3)$-invariants $I_1, I_1^\ast, \dots, I_{11}, I_{11}^\ast$ with full $\mathrm{SO}(3)$-invariance proofs.
   * Cyclic index-substitution operator $\mathtt{L}_\varsigma$, spectral projections $\xi_1, \xi_q, \xi_{\bar q}$, internal direct-sum decomposition $\mathfrak{T}^3 = \bigoplus_{w=0}^3 \mathfrak{T}^3_w$, splitting $\mathfrak{T}^3_2 = \mathfrak{T}^{3,q}_2 \oplus \mathfrak{T}^{3,\bar q}_2$, antilinear conjugation equivalence, irreducibility (`Representation.IsIrreducible`) of $\mathfrak{T}^3_0$ ($\dim = 1$), $\mathfrak{T}^{3,\bar q}_2$ ($\dim = 5$), $\mathfrak{T}^{3,q}_2$ ($\dim = 5$), and $\mathfrak{T}^3_3$ ($\dim = 7$), and threefold irreducible weight-$1$ decomposition of $\mathfrak{T}^3_1$ ($3 + 3 + 3$).
3. **Orthonormal basis of $\mathfrak{T}^{3,\bar q}_2$ & invariant form $K$ (Section 4)**:
   * Explicit orthonormal basis $\{E_1, E_2, E_3, E_4, E_5\}$ of $\mathfrak{T}^{3,\bar q}_2$, coordinate isomorphism $\mathbb{C}^5 \simeq \mathfrak{T}^{3,\bar q}_2$, and evaluation of all $22$ quadratic invariants in coordinates.
   * Symmetric bilinear form $K(u, v) = u^1 v^1 + u^2 v^2 + u^3 v^3 + q(u^4 v^5 + u^5 v^4)$, $5 \times 5$ matrix $(K_{AB})$ (symmetry, unitarity, $\det K = e^{i\pi/3}$, $K^6 = I_5$, characteristic polynomial $(X - 1)^3(X - q)(X + q)$, eigenvalues $1, 1, 1, q, -q$, unitary congruence, and real-orthogonal invariance of $K^6$, $\det K$, characteristic polynomial, and eigenvalues), and $I_2$-regularity.
4. **Auxiliary matrix $H$, Clifford algebra & right biunits (Section 5, Theorem 2)**:
   * Factorization $(T \diamond U \diamond V)_{ijk} = T_{ijp} H_{pk}$ via $H_{pk} = \mathrm{Tr}(U^{(3)}_p V^{(3)}_k)$, $q$-Levi-Civita tensor $\tau_{ijk}$, symmetric/skew-symmetric decomposition $H = H_{\mathtt{symm}} + H_{\mathtt{skew}}$, Clifford algebra `CliffordAlgebra quadMapK`, and Theorem 2 proving that for any $I_2$-regular $U \in \mathfrak{T}^{3,\bar q}_2$, $\hat U = \sqrt{\frac{3}{q I_2(U)}}\,U$ is a right biunit of $(\mathfrak{T}^3, \diamond)$.

## File Map

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 1–2 (Semiheaps & contractions) | `PaperLib/Algebra/Semiheap/Defs.lean`, `TernaryAlgebra.lean`, `Hypermatrix.lean`, `ContractionDiagram.lean`, `HypermatrixBiunit.lean` | `Ternar`, `Semiheap`, `Semiheap.IsRightBiunit`, `TernaryAlgebra`, `Hypermatrix.ternaryProd₁`..`ternaryProd₄`, `contractionDiagram_classification_diagrams`, `Hypermatrix.diagBiunit` |
| Sections 1–3 (Pauli principle, $\mathrm{SO}(3)$ action, $22$ invariants) | `Papers/arxiv_2405_17907/TensorInvariants.lean` | `qRoot`, `T3`, `IsTernaryPauli`, `so3TensorRep`, `hermMetric`, `linInv`, `invI₁`..`invI₁₁Star` |
| Section 3 (Spectral projections & weight subspaces) | `Papers/arxiv_2405_17907/Subspaces.lean` | `substCyclic`, `projOne`, `projQ`, `projQConj`, `subspaceW0`, `subspaceW1`, `subspaceW2`, `subspaceW3`, `subspaceW2Q`, `subspaceW2QConj`, `isInternal_weightSubspaces` |
| Section 3 (Irreducibility & weight-$1$ decomposition) | `Papers/arxiv_2405_17907/Irreducibility.lean` | `tens3`, `subspaceW0_isIrreducible`, `subspaceW2QConj_isIrreducible`, `subspaceW2Q_isIrreducible`, `subspaceW3_isIrreducible`, `subspaceW1Comp₁_isIrreducible`..`₃`, `isInternal_w1CompInW1` |
| Sections 3–5 ($\mathrm{SO}(3)$ product equivariance, basis, form $K$, Clifford algebra, Theorem 2) | `Papers/arxiv_2405_17907/Biunits.lean` | `so3TensorRep_ternaryProd₁`..`₄`, `basisE`, `coordEquivW2QConj`, `invariants_coordTensor`, `matK`, `matK_charpoly`, `matK_realOrthogonal_invariants`, `auxMatH`, `qLeviCivita`, `quadMapK`, `isRightBiunit_smul_of_isI2Regular`, `exists_rightBiunit_of_isI2Regular` |
| Sections 1, 3, 4 (Formalization notes counterexamples & repairs) | `Papers/arxiv_2405_17907/Errata.lean` | `erratum_weightOne_counterexample_and_repair`, `erratum_ternaryProducts_counterexample_and_repair`, `erratum_det_matK_counterexample`, `det_matK_unitary_congruence_iff` |
