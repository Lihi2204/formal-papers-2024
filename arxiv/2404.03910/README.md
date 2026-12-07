# On Combinatorial Structure and Algebraic Characterizations of Distance-Regular Digraphs (`arXiv:2404.03910v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Giusy Monzillo and Safet
Penjić, *On combinatorial structure and algebraic characterizations of distance-regular digraphs*
(`arXiv:2404.03910v1`, 2024-04-05), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Giusy Monzillo and Safet
Penjić, *On combinatorial structure and algebraic characterizations of distance-regular digraphs*
(`arXiv:2404.03910v1`, submitted 2024-04-05; compiled source
`directed-distance-regular-graphs_v41.tex`).

### 1. Theorem 2.4 (Section 2.2, lines 747–756 of `arXiv:2404.03910v1`)

#### Compiled statement

In Section 2.2 (`directed-distance-regular-graphs_v41.tex`, lines 747–756, citing `[AS, Chapter 7]`,
i.e., S. Axler, *Linear Algebra Done Right*), Theorem 2.4 states that for a complex
square matrix $A \in \mathrm{Mat}_X(\mathbb{C})$ indexed by a finite set $X$, the following four
conditions are mutually equivalent:

1. $A$ is normal ($A \overline{A}^{\mathsf{T}} = \overline{A}^{\mathsf{T}} A$).
2. $\mathbb{C}^{|X|}$ has an orthonormal basis consisting of eigenvectors of $A$.
3. $A$ is a diagonalizable matrix.
4. For every eigenvalue $\lambda$ of $A$, the algebraic multiplicity of $\lambda$ equals the
   geometric multiplicity of $\lambda$.

#### Note

Over $\mathbb{C}$, the Complex Spectral Theorem (`[AS, Chapter 7]`) establishes `(i) ↔ (ii)`,
standard Jordan/eigenspace theory establishes `(iii) ↔ (iv)`, and unitary diagonalizability gives
`(i) → (iii)`. However, the converse implication `(iii)/(iv) → (i)/(ii)` does not hold in general:
a complex matrix (including the $0$–$1$ adjacency matrix of a simple strongly connected digraph)
can be diagonalizable by an invertible non-unitary change-of-basis matrix without commuting with
its conjugate transpose.

#### Counterexample and sharp Lean 4 formalization (`Preliminaries.lean`)

In `Papers/arxiv_2404_03910/Preliminaries.lean`:

* **Counterexample satisfying all standing paper assumptions**:
  `Papers.arxiv_2404_03910.exists_simple_stronglyConnected_diagonalizable_not_normal` constructs
  the $3$-vertex simple (loopless, multiplicity-free) strongly connected digraph on `Fin 3` with
  directed edges `0 → 1`, `1 → 2`, `2 → 0`, and chord `0 → 2`. Its complex adjacency matrix $A$ is
  annihilated by the separable cubic polynomial $t^3 - t - 1$ (discriminant $-23 \ne 0$), hence is
  diagonalizable over $\mathbb{C}$ and satisfies `algMult A μ = geomMult A μ` for every
  $\mu \in \mathbb{C}$, while $(A^{\mathsf{H}} A)_{0,0} = 1 \ne 2 = (A A^{\mathsf{H}})_{0,0}$, so
  $A$ is not normal.
* **Sharp proved statements**:
  * `(i) ↔ (ii)`: `Papers.arxiv_2404_03910.isStarNormal_iff_orthonormalBasis_eigenvectors`
  * `(iii) ↔ (iv)`: `Papers.arxiv_2404_03910.isDiagonalizable_iff_algMult_eq_geomMult`
  * `(i) → (iii)`: `Papers.arxiv_2404_03910.isDiagonalizable_of_isStarNormal`

#### Downstream impact note on Proposition 2.14 (Section 2.5, lines 1015–1049)

In Section 2.5 (`directed-distance-regular-graphs_v41.tex`, lines 1035–1038), the proof of
Proposition 2.14 cites an orthonormal eigenbasis $A = P \Lambda \overline{P}^{\mathsf{T}}$
under the hypothesis that the $k$-regular digraph adjacency matrix $A$ is diagonalizable. Although
diagonalizability does not supply a unitary matrix $P$, the statement of Proposition 2.14 itself
holds unchanged under `Matrix.IsDiagonalizable`: for a diagonalizable matrix $A$, algebraic and
geometric multiplicities of the eigenvalue $k$ coincide, and on a $k$-regular digraph the geometric
multiplicity $\dim_{\mathbb{C}} \ker(A - k I)$ equals the number of connected components directly.
Proposition 2.14 is proved as stated under `(G.adjMatrix ℂ).IsDiagonalizable` in
`Papers.arxiv_2404_03910.natCard_wcc_eq_algMult_deg`,
`Papers.arxiv_2404_03910.card_wcc_eq_algMult_deg`, and
`Papers.arxiv_2404_03910.card_wcc_eq_iff_algMult_deg_eq` (`Preliminaries.lean`). All main
distance-regularity theorems in Sections 3–13 remain unaffected because distance-regular digraphs
satisfy $A^{\mathsf{T}} \in \mathcal{A}$ and therefore have genuinely normal adjacency matrices.

## Source & Attribution

- **Title**: *On combinatorial structure and algebraic characterizations of distance-regular digraphs*
- **Author(s)**: Giusy Monzillo, Safet Penjić (University of Primorska)
- **Copyright**: Copyright © 2024 Giusy Monzillo, Safet Penjić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.03910 (formalized version: `arXiv:2404.03910v1`, submitted 2024-04-05; arXiv math.CO (2024); `directed-distance-regular-graphs_v41.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Highlights

Let $\Gamma = (X, \mathcal{E})$ be a finite simple (loopless, multiplicity-free) strongly connected
digraph of diameter $D$ with complex adjacency matrix $A$, adjacency algebra
$\mathcal{A} = \mathbb{C}[A]$, and distance-$i$ matrices $A_0 = I, A_1 = A, \dots, A_D$. Every
definition, figure witness, lemma, proposition, theorem, and corollary in Sections 1–13 of
`arXiv:2404.03910v1` is formalized under standard Lean axioms inside
`namespace Papers.arxiv_2404_03910` (zero custom axioms and zero external megatheorems):

1. **Eight-way main equivalence (`main_distanceRegularDigraph_tfae`, Theorem 1.1)**:
   establishes the mutual equivalence of:
   - `(i)` uniform equitability of the out-sphere partitions $\{\Gamma_i^{\rightarrow}(x)\}_{i=0}^D$
     (`IsDistanceRegularDigraph G`),
   - `(ii)` uniform equitability of the in-sphere partitions $\{\Gamma_i^{\leftarrow}(x)\}_{i=0}^D$,
   - `(iii)` the distance relations $(X, \{R_i\}_{i=0}^D)$ forming a commutative association scheme,
   - `(iv)` $\mathcal{A}$ being the Bose–Mesner algebra of a commutative $D$-class association scheme,
   - `(v)` $A^{\mathsf{T}} \in \{A_0, \dots, A_D\}$ together with the right-multiplication closure
     $A_i A = \sum_{h=0}^D p^h_{i1} A_h$,
   - `(vi)` the two-way distance relations $(X, \{R_{\boldsymbol{i}}\}_{\boldsymbol{i} \in \Delta})$
     forming a commutative $D$-class association scheme (`|\Delta| = D + 1`),
   - `(vii)` regularity, spectrally maximum diameter ($d + 1 = D + 1$ distinct eigenvalues), and
     polynomial membership $A^{\mathsf{T}}, A_D \in \mathbb{C}[A]$,
   - `(viii)` the **spectral excess theorem for distance-regular digraphs**: regularity of valency
     $k$, spectrally maximum diameter, $A^{\mathsf{T}} \in \mathbb{C}[A]$, and equality between the
     mean antipodal out-sphere size $\frac{1}{|X|} \sum_{x \in X} |\Gamma_D^{\rightarrow}(x)|$ and
     $|X| \bigl(\sum_{\mu \in \mathrm{spec}(\Gamma)} \frac{|\pi_k|^2}{m(\mu)|\pi_\mu|^2}\bigr)^{-1}$.
2. **Combinatorial & algebraic characterizations A–J (Sections 4–13)**:
   includes Damerell's association-scheme and girth–diameter theorems ($A_i^{\mathsf{T}} = A_{g-i}$
   and $D \in \{g, g - 1\}$ for $g \ge 3$), $P$-polynomial association-scheme realizations,
   Comellas–Fiol–Gimbert–Mitjana walk-counting and distance-polynomial characterizations,
   left-multiplication recurrences, equivalence with Damerell and Wang–Suzuki formulations,
   Gram–Schmidt construction and Fejér positivity of predistance polynomials, and the undirected
   specialization (`[Fsp, Proposition 2]`).
3. **Concrete non-symmetric intended-domain witness (`figOneDigraph`, Figure 1)**:
   constructs the $6$-vertex $2$-regular non-symmetric ($A^{\mathsf{T}} = A_2 \ne A$) digraph of
   diameter $3$ from Figure 1 on `Fin 6`, verifies its out-spheres and equitable parameters,
   evaluates both sides of the spectral excess identity to $1$ (`figOneDigraph_spectral_excess_eq_one`),
   and proves joint satisfiability of all hypotheses and all eight equivalent conditions of
   Theorem 1.1 (`figOneDigraph_satisfies_all_main_conditions`).

Section 14 (*Further directions*) poses an open problem (Research problem 14.1) asking whether
$A^{\mathsf{T}} \in \{A_0, \dots, A_D\}$ and $A_D \in \mathbb{C}[A]$ already imply
$A^{\mathsf{T}} \in \mathbb{C}[A]$ for regular digraphs with $D = d$, and contains no proved
theorems. For the sharp split of Theorem 2.4 between normality and diagonalizability and its
$3$-vertex strongly connected digraph counterexample, see `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section / Result (`directed-distance-regular-graphs_v41.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1 Introduction, Figure 1 & §4 Definitions | [`Defs.lean`](Papers/arxiv_2404_03910/Defs.lean) | `outSphere`, `inSphere`, `distMatrix`, `distMatrixFam`, `distRelFam`, `adjAlgebra`, `distSpan`, `IsDigraphEquitablePartition`, `IsDistanceFaithfulPartition`, `IsDistanceRegularAround`, `IsDistanceRegularDigraph`, `IsDamerellDistanceRegular`, `IsWeaklyDistanceRegularCFG`, `IsWeaklyDistanceRegularWS`, `IsPPolynomialOrdering`, `figOneDigraph`, `figOneDigraph_isDistanceRegularDigraph` |
| §1 Theorem 1.1, §12 Characterization I & §13 Characterization J | [`SpectralExcess.lean`](Papers/arxiv_2404_03910/SpectralExcess.lean) | `isDistanceRegularDigraph_iff_regular_diam_and_transpose_distDiam_poly`, `undirected_isDistanceRegularDigraph_iff_diam_and_distDiam_poly`, `isDistanceRegularDigraph_iff_spectral_excess`, `main_distanceRegularDigraph_tfae`, `figOneDigraph_spectral_excess_eq_one`, `figOneDigraph_satisfies_all_main_conditions` |
| §2.2, §2.5 Preliminaries (Results 2.1–2.8, Lemma 2.13, Proposition 2.14) | [`Preliminaries.lean`](Papers/arxiv_2404_03910/Preliminaries.lean) | `specFinset`, `numDistinctEigenvalues`, `algMult`, `geomMult`, `adjMatrix_pow_apply_eq_walk_card`, `isStronglyConnected_iff_isIrreducible_adjMatrix`, `perron_frobenius_digraph`, `isStarNormal_iff_orthonormalBasis_eigenvectors`, `isDiagonalizable_iff_algMult_eq_geomMult`, `exists_simple_stronglyConnected_diagonalizable_not_normal`, `simultaneouslyDiagonalizable_iff_commute`, `exists_unitary_simultaneous_diag_of_set_commute`, `hoffman_mcandrew_iff`, `hoffman_mcandrew_min_poly`, `isStarNormal_iff_conjTranspose_eq_aeval`, `algMult_deg_eq_one`, `card_wcc_eq_algMult_deg` |
| §2.2, §12.1 & §13.2 Spectral Idempotents & Trace Inner Product | [`SpectralInner.lean`](Papers/arxiv_2404_03910/SpectralInner.lean) | `eigenProj`, `aeval_eq_sum_eigenProj`, `trace_eigenProj`, `finrank_adjoin_normal`, `basisAdjoinNormalPow`, `matTraceInner`, `polyTraceInner`, `polyTraceInner_eq_sum_spectrum` |
| §2.3–2.4 & §3 Weakly Distance-Regular Digraphs & Distance-Matrix Algebras | [`WeakDistanceRegular.lean`](Papers/arxiv_2404_03910/WeakDistanceRegular.lean) | `dist_eq_of_boseMesner_basis_apply_eq_one`, `distMatrix_mem_boseMesner_of_generates`, `weaklyDistanceRegularCFG_tfae`, `isStarNormal_iff_damerell_of_weaklyDistanceRegularCFG`, `isStarNormal_and_finrank_adjAlgebra_of_transpose_mem_and_aeval`, `exists_real_poly_distMatrix_two_of_diam_two`, `exists_real_poly_distMatrixFam_of_mul_adjMatrix`, `intersection_numbers_of_mul_adjMatrix_mem`, `numDistinctEigenvalues_eq_diam_add_one_and_transpose_mem` |
| §4–5 Damerell Theory, $P$-Polynomial Schemes & Characterizations A–B | [`DistanceRegular.lean`](Papers/arxiv_2404_03910/DistanceRegular.lean) | `exists_distanceFaithful_equitable_of_mem_boseMesner`, `isCommAssociationScheme_of_isDamerellDistanceRegular`, `dist_symm_const_of_isDistanceRegularDigraph`, `inSphere_equitable_and_set_eq_of_isDistanceRegularDigraph`, `damerell_transpose_and_diam_eq_girth_or_pred`, `isDistanceRegularDigraph_polynomial_and_comm`, `isDistanceRegularDigraph_iff_isCommRelAssociationScheme`, `pPolynomialOrdering_diam_and_distMatrix`, `isDistanceRegularDigraph_of_isPPolynomialOrdering`, `isDistanceRegularDigraph_iff_adjAlgebra_eq_boseMesner` |
| §6–11 Characterizations C, C', C'', D, E, F, F', G, G', H | [`Characterizations.lean`](Papers/arxiv_2404_03910/Characterizations.lean) | `isDistanceRegularDigraph_iff_transpose_and_rightMul_endomorphism`, `isDistanceRegularDigraph_iff_transpose_and_mul_adjMatrix`, `isDistanceRegularDigraph_iff_transpose_and_leftMul_endomorphism`, `isDistanceRegularDigraph_iff_transpose_and_basis_adjAlgebra`, `characterization_c_double_prime_tfae`, `isDistanceRegularDigraph_iff_transpose_and_distPoly`, `isDistanceRegularDigraph_iff_transpose_and_weaklyDistanceRegularCFG`, `adjMatrix_mul_coeff_eq_zero_of_gt`, `adjMatrix_mul_coeff_ne_zero_of_eq_succ`, `distSpan_mul_mem_and_numDistinctEigenvalues_and_transpose_of_adjMatrix_mul`, `isDistanceRegularDigraph_iff_inSphere_equitable`, `isDistanceRegularDigraph_iff_transpose_and_adjMatrix_mul`, `isDistanceRegularDigraph_iff_outSphere_inter_outSphere_one`, `isDistanceRegularDigraph_iff_isDamerellDistanceRegular`, `isDistanceRegularDigraph_iff_twoWay_commRelAssociationScheme` |
| §12.1 & §13.3 Predistance Polynomials, Hoffman Sum & Lagrange Top Formula | [`Predistance.lean`](Papers/arxiv_2404_03910/Predistance.lean) | `IsPredistancePolySeq`, `monicOrthoPoly`, `existsUnique_predistancePolySeq_digraph`, `sum_aeval_predistancePolySeq_eq_allOnes`, `specProd`, `predistancePoly_top_eval_eq` |
| §12.2 & §13.1 Diameter Predistance Induction & Spectral Excess Bound | [`PredistanceExcess.lean`](Papers/arxiv_2404_03910/PredistanceExcess.lean) | `eq_predistancePoly_top_of_distMatrix_diam_eq_aeval`, `distMatrix_eq_aeval_predistancePoly_of_adjTranspose_and_diam_mem`, `isDistanceRegularDigraph_of_adjTranspose_and_diam_mem`, `avg_outSphere_diam_le_predistancePoly_top`, `avg_outSphere_diam_eq_predistancePoly_top_iff`, `avg_outSphere_diam_le_spectral_excess`, `avg_outSphere_diam_eq_spectral_excess_iff` |
| Root umbrella module | [`../arxiv_2404_03910.lean`](Papers/arxiv_2404_03910/) | Re-exports all modules above |
