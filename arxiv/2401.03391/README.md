# More MDS Codes of Non-Reed–Solomon Type

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *"More MDS codes of non-Reed-Solomon type"* by Yansheng Wu, Ziling Heng, Chengju Li, and Cunsheng Ding (`arXiv:2401.03391v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three minor statement discrepancies encountered during the Lean 4 formalization of Yansheng Wu, Ziling Heng, Chengju Li, and Cunsheng Ding, *"More MDS codes of non-Reed-Solomon type"* (`arXiv:2401.03391v1`, `main.tex`). In each case, the underlying mathematical method in the paper is sound, and both the sharp amended statements and concrete finite-field counterexamples satisfying the standing assumptions ($4 \le k + 1 \le n \le q$, pairwise distinct evaluation points $\alpha_1, \dots, \alpha_n \in \mathrm{GF}(q)$) are proved in `Papers/arxiv_2401_03391/NearMDSCharacterization.lean` and `Papers/arxiv_2401_03391/Examples.lean`.

---

### 1. Section V.A, Theorem 8 (`main.tex` lines 641–649 vs. line 706)

#### Source Statement (`arXiv:2401.03391v1`)

In Section V.A (`main.tex`, lines 641–649), Theorem 8 states that the dual code $\mathcal{C}_2^\perp$ is almost MDS (AMDS) if and only if one of two global conditions (1) or (2) holds:

- **(1)** $\{\alpha_1, \dots, \alpha_n\}$ is an $(n, k-2, \tau)$-set in $\mathrm{GF}(q)$ (i.e., $\forall J \in \binom{[n]}{k-2},\; \tau \ne \sum_{i \in J} \alpha_i$) and $\mathcal{C}_2$ is not MDS; or
- **(2)** For every subset $J \subseteq \{1, \dots, n\}$ of size $k - 2$, $\pi \ne \sum_{i \in J} \alpha_i^2 + \sum_{i < j \in J} \alpha_i \alpha_j$ (printed with index variable $I$ on line 647) and $\mathcal{C}_2$ is not MDS.

#### Discussion

In the proof of Theorem 8 (`main.tex`, lines 682–684 and 706–708), Case (4) shows that for a fixed $(k - 2)$-element subset $J \subseteq \{1, \dots, n\}$, the $k - 1$ columns of $G_2$ indexed by $J$ together with $\mathbf{u}_3 = (0, \dots, 0, 1, \tau, \pi)^T$ are linearly independent if and only if
$$\tau \ne \sum_{i \in J} \alpha_i \quad \text{or} \quad \pi \ne \sum_{i \in J} \alpha_i^2 + \sum_{i < j \in J} \alpha_i \alpha_j.$$
Consequently, as stated on line 706 of the proof, every $k - 1$ columns of $G_2$ are linearly independent if and only if
$$\forall J \in \binom{[n]}{k-2},\; \left(\tau \ne \sum_{i \in J} \alpha_i \;\lor\; \pi \ne \sum_{i \in J} \alpha_i^2 + \sum_{i < j \in J} \alpha_i \alpha_j\right).$$
In the theorem statement on lines 644–647, the universal quantifier $\forall J \in \binom{[n]}{k-2}$ was distributed across the disjunction $\lor$ into Cases (1) and (2). While both Case (1) and Case (2) are sufficient for $\mathcal{C}_2^\perp$ to be AMDS, neither is necessary when different $(k - 2)$-element subsets satisfy different branches of the disjunction.

#### Formalized Counterexample and Amended Statement

- **Counterexample (`Papers.arxiv_2401_03391.counterexample_thm8_dual_amds`)**:
  Take $q = 5$ (`ZMod 5`), $k = 3$, $n = 4$ (so $4 \le k + 1 = 4 \le n = 4 \le q = 5$), $\boldsymbol{\alpha} = (0, 1, 2, 3)$, and $(\delta, \tau, \pi) = (0, 1, 4)$. Here $k - 2 = 1$, so $(k - 2)$-element subsets are singletons $J = \{i\}$ with $\sum_{j \in J} \alpha_j = \alpha_i$ and $\sum_{j \in J} \alpha_j^2 + \sum_{j_1 < j_2 \in J} \alpha_{j_1} \alpha_{j_2} = \alpha_i^2$.
  - At $J_1 = \{1\}$, $\alpha_1 = 1 = \tau$ (while $\alpha_1^2 = 1 \ne 4 = \pi$), so Case (1) fails.
  - At $J_2 = \{2\}$, $\alpha_2^2 = 2^2 = 4 = \pi$ (while $\alpha_2 = 2 \ne 1 = \tau$), so Case (2) fails.
  - However, no singleton $J = \{i\}$ satisfies $\alpha_i = 1$ and $\alpha_i^2 = 4$ simultaneously, while the columns indexed by $J_1 = \{1\}$, $\mathbf{u}_1$, and $\mathbf{u}_3$ are linearly dependent. Thus $\mathcal{C}_2^\perp$ has parameters $[7, 4, 3]$ over $\mathrm{GF}(5)$ and is AMDS.
- **Amended equivalence and sufficient cases**:
  - `Papers.arxiv_2401_03391.isAMDS_euclideanDual_c2Code_iff`: proves the exact necessary and sufficient condition with the pointwise disjunction inside $\forall J \in \binom{[n]}{k-2}$ matching line 706 of the proof.
  - `Papers.arxiv_2401_03391.isAMDS_euclideanDual_c2Code_of_case1` and `Papers.arxiv_2401_03391.isAMDS_euclideanDual_c2Code_of_case2`: prove the sufficiency of Cases (1) and (2) as stated in Theorem 8.

---

### 2. Section V.C, Theorem 10 (`main.tex` lines 766–774)

#### Source Statement (`arXiv:2401.03391v1`)

In Section V.C (`main.tex`, lines 766–774), Theorem 10 characterizes when $\mathcal{C}_2$ is AMDS by applying the column analysis of Theorem 8 to the $(n + 3 - k) \times (n + 3)$ parity-check matrix $H$ from Theorem 9 (Eq. (7), lines 725–734), stating that $\mathcal{C}_2$ is AMDS if and only if (1) $\{\alpha_1, \dots, \alpha_n\}$ is an $(n, k-1, \delta)$-set and $\mathcal{C}_2$ is not MDS, or (2) for any subset $J \subseteq \{1, \dots, n\}$ of size $n + 1 - k$,
$$\pi - b - \delta(\tau - a) \ne \sum_{i \in J} \alpha_i^2 + \sum_{i \ne j \in J} \alpha_i \alpha_j$$
and $\mathcal{C}_2$ is not MDS, where $a = \sum_{i=1}^n \alpha_i$ and $b = -\sum_{1 \le i < j \le n} \alpha_i \alpha_j + \left(\sum_{i=1}^n \alpha_i\right)^2$.

#### Discussion

In the parity-check matrix $H$ of Eq. (7) (`main.tex`, lines 731–733), the $(n + 1)$-th column has entry $-1$ in row $n - k$, entry $\delta - a$ in row $n + 1 - k$, and entry $\pi - b - \delta(\tau - a)$ in row $n + 2 - k$. Rescaling this column by $-1$ so that its leading nonzero entry in row $n - k$ is $+1$ (matching the normalization of $\mathbf{u}_3 = (0, \dots, 0, 1, \tau, \pi)^T$ in $G_2$) negates the bottom entry to $-(\pi - b - \delta(\tau - a)) = b - \pi + \delta(\tau - a)$. Consequently:

1. For a subset $J \subseteq \{1, \dots, n\}$ of size $n + 1 - k$ and its complement $I = \{1, \dots, n\} \setminus J$ of size $k - 1$, linear dependence of the $n + 2 - k$ columns of $H$ indexed by $J$ and column $n + 1$ holds if and only if
   $$\sum_{i \in J} \alpha_i = a - \delta \quad \text{and} \quad \pi - b - \delta(\tau - a) = -\left(\sum_{i \in J} \alpha_i^2 + \sum_{i < j \in J} \alpha_i \alpha_j\right),$$
   which is algebraically equivalent (`c2_compl_quad_identity`, `subsetPairProdSum_add_eq_iff_compl`) to the dual condition on $I = \{1, \dots, n\} \setminus J$:
   $$\sum_{i \in I} \alpha_i = \delta \quad \text{and} \quad \sum_{i < j \in I} \alpha_i \alpha_j + \pi = \tau \sum_{i \in I} \alpha_i.$$
2. As in Theorem 8, the universal quantifier over $J \in \binom{[n]}{n+1-k}$ (or $I \in \binom{[n]}{k-1}$) scopes over the disjunction of the two inequalities rather than distributing across them. Note that Corollary 11 (lines 779–789) assumes that $\{\alpha_1, \dots, \alpha_n\}$ is both an $(n, k-1, \delta)$-set and an $(n, k-2, \tau)$-set (falling under Case (1) of Theorem 8 and Case (1) of Theorem 10), so Corollary 11 is unaffected and holds verbatim.

#### Formalized Counterexamples and Amended Statements

- **False-negative counterexample (`Papers.arxiv_2401_03391.counterexample_thm10_amds_false_negative`)**:
  Over $q = 5$ (`ZMod 5`) with $k = 3$, $n = 4$ ($4 \le k + 1 \le n \le q$), $\boldsymbol{\alpha} = (0, 1, 2, 3)$, and $(\delta, \tau, \pi) = (1, 0, 3)$, we have $a = 1$, $b = 0$, and $\pi - b - \delta(\tau - a) = 4 \pmod 5$. Both Case (1) and Case (2) of Theorem 10 fail (at $I = \{0, 1\}$, $\alpha_0 + \alpha_1 = 1 = \delta$, and at $J = \{2, 3\}$, $\alpha_2^2 + \alpha_3^2 + \alpha_2 \alpha_3 = 4 = \pi - b - \delta(\tau - a)$), yet $\mathcal{C}_2$ has parameters $[7, 3, 4]$ over $\mathrm{GF}(5)$ and is AMDS.
- **False-positive counterexample (`Papers.arxiv_2401_03391.counterexample_thm10_amds_false_positive`)**:
  Over $q = 7$ (`ZMod 7`) with $k = 3$, $n = 4$ ($4 \le k + 1 \le n \le q$), $\boldsymbol{\alpha} = (0, 1, 2, 3)$, and $(\delta, \tau, \pi) = (4, 0, 4)$, we have $a = 6$, $b = 4$, and $\pi - b - \delta(\tau - a) = 3 \pmod 7$. As $J$ ranges over all $2$-element subsets of $\{0, 1, 2, 3\}$, $\sum_{i \in J} \alpha_i^2 + \sum_{i < j \in J} \alpha_i \alpha_j$ takes values in $\{0, 1, 2, 4, 5, 6\}$ and never equals $3$, while $I = \{1, 3\}$ satisfies $\alpha_1 + \alpha_3 = 4 = \delta$, so Case (2) of Theorem 10 as printed holds. However, at $J = \{0, 2\}$ (complement of $I = \{1, 3\}$), $-\left(\alpha_0^2 + \alpha_2^2 + \alpha_0 \alpha_2\right) = -4 \equiv 3 = \pi - b - \delta(\tau - a) \pmod 7$, producing a nonzero codeword in $\mathcal{C}_2$ of Hamming weight $3 < 4 = n + 3 - k$, so $\mathcal{C}_2$ is not AMDS.
- **Amended equivalences and sufficient cases**:
  - `Papers.arxiv_2401_03391.isAMDS_c2Code_iff` and `Papers.arxiv_2401_03391.isAMDS_c2Code_iff_compl`: prove the exact necessary and sufficient characterizations both in terms of $I \in \binom{[n]}{k-1}$ and in terms of $J \in \binom{[n]}{n+1-k}$ with $-(\sum_{i \in J} \alpha_i^2 + \sum_{i < j \in J} \alpha_i \alpha_j)$.
  - `Papers.arxiv_2401_03391.isAMDS_c2Code_of_case1` and `Papers.arxiv_2401_03391.isAMDS_c2Code_of_case2_repaired`: prove the sufficiency of Case (1) as stated in Theorem 10 and of Case (2) with the amended sign.

---

### 3. Section VI.A, Example 5 (`main.tex` lines 812–815)

#### Source Statement (`arXiv:2401.03391v1`)

In Section VI.A (`main.tex`, lines 812–815), Example 5 states:
> *"Let $n = 4$ and $\mathrm{GF}(8)^* = \langle w \rangle$. Suppose that $\mathbf{a} = (0, 1, w, w^2)$, $(\delta, \tau, \pi) = (w^2, w^2, w^5)$, and $k = 3$. Then the code $\mathcal{C}_2$ is MDS and the covering radius $\rho(RL(\mathbf{a}, \delta, k, n+2)^\perp) = 3$."*

#### Discussion

For $\mathbf{a} = (0, 1, w, w^2)$ and $k = 3$ over any field in which $0, 1, w, w^2$ are pairwise distinct, the $2$-element subset $I = \{1, 4\}$ has sum $\alpha_1 + \alpha_4 = 0 + w^2 = w^2 = \delta$ (violating Condition (1) of Theorem 7, so $RL(\mathbf{a}, w^2, 3, 6)$ is not MDS) and the $1$-element subset $J = \{4\}$ has sum $\alpha_4 = w^2 = \tau$ (violating Condition (2) of Theorem 7). In $\mathrm{GF}(8) = \mathbb{F}_2[w]/(w^3 + w + 1)$, the locus $\mathbf{a} = (0, 1, w, w^2)$ makes $\mathcal{C}_2$ MDS with parameters $(\delta, \tau, \pi) = (w^5, w^5, w^4)$, whereas rescaling the locus by $w^4$ to $\mathbf{a}' = w^4 \cdot (0, 1, w, w^2) = (0, w^4, w^5, w^6)$ yields the printed parameter triple $(\delta', \tau', \pi') = (w^4 \cdot w^5, w^4 \cdot w^5, w^8 \cdot w^4) = (w^2, w^2, w^5)$.

#### Formalized Counterexample and Amended Statements

- **Counterexamples (`Papers.arxiv_2401_03391.counterexample_example5_printed_not_isMDS`, `Papers.arxiv_2401_03391.counterexample_example5_printed_gf8`)**:
  Proves over any field $F$ and any $w \in F$ with $(0, 1, w, w^2)$ pairwise distinct (and specifically for $w = \gamma \in \mathrm{GF}(8)$) that $\mathcal{C}_2((0, 1, w, w^2), w^2, w^2, w^5, 3)$ is not MDS.
- **Amended Example 5 theorems (`Papers.arxiv_2401_03391.example5_repaired_params_gf8`, `Papers.arxiv_2401_03391.example5_repaired_locus_gf8`)**:
  Proves over $\mathrm{GF}(8)$ both that $\mathbf{a} = (0, 1, w, w^2)$ with $(\delta, \tau, \pi) = (w^5, w^5, w^4)$ and the $w^4$-rescaled locus $\mathbf{a}' = (0, w^4, w^5, w^6)$ with the printed $(\delta, \tau, \pi) = (w^2, w^2, w^5)$ yield $[7, 3, 5]$ MDS codes $\mathcal{C}_2$, dual Roth–Lempel covering radius $\rho(RL^\perp) = 3$, and deep hole $\mathbf{u}$.

## Source & Attribution

- **Title**: *More MDS codes of non-Reed-Solomon type*
- **Author(s)**: Yansheng Wu, Ziling Heng, Chengju Li, Cunsheng Ding
- **Copyright**: Copyright © 2024 Yansheng Wu, Ziling Heng, Chengju Li, Cunsheng Ding (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.03391 (`arXiv:2401.03391v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, theorems, corollaries, and concrete finite-field examples from Sections I–VI of `arXiv:2401.03391v1` under standard Lean axioms, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`TauCeti.LinearCode`, `TauCeti.IsMDS`, `TauCeti.IsAMDS`, `TauCeti.IsNMDS`, `TauCeti.grsCode`, `TauCeti.reedSolomonCode`, `TauCeti.grsVandermonde`, `TauCeti.coveringRadius`, `TauCeti.hammingDistInf`, `TauCeti.parityExtension`, `TauCeti.IsMonomialEquivalent`, `TauCeti.IsPermutationEquivalent`, `CodingTheory.IsEquivalentReedSolomon`, `CodingTheory.rothLempelCode`, `Finset.completeHomog`, `Matrix.genVandermonde`, and `GaloisField`):

1. **Generalized Vandermonde Determinants and Homogeneous Symmetric Polynomials (Section II.B)**:
   Recursive definition and weak-composition monomial sum expansion of the complete homogeneous symmetric polynomials $P_{r, l}(x_1, \dots, x_l)$ (bridged to `Finset.completeHomog`), permutation invariance, low-degree specializations $P_{1, l}$ and $P_{2, l}$, generalized Vandermonde matrices (bridged to `Matrix.genVandermonde`), Lemma 2 (`det_genVandermonde`), and the shifted-top-exponent determinant evaluations used in the submatrix analysis of $G_2$.
2. **Linearly Dependent Coordinate Extensions and Deep Holes (Section II.C)**:
   Linearly dependent coordinate extensions $\overline{\mathcal{C}}(\mathbf{u})$, identification of $\overline{\mathcal{C}}(-\mathbf{1})$ with the classical parity extension (`TauCeti.parityExtension`), the minimum distance dichotomy $\overline{d} \in \{d, d + 1\}$, Lemma 3 (generator and parity-check matrix presentations), Lemma 4 (the deep-hole characterization of MDS extensions: $\overline{\mathcal{C}}(\mathbf{u})$ is MDS iff $\rho(\mathcal{C}^\perp) = k$ and $\mathbf{u}$ is a deep hole of $\mathcal{C}^\perp$), and Lemma 5 (descent of Reed–Solomon monomial equivalence from $\overline{\mathcal{C}}(\mathbf{u})$ to $\mathcal{C}$).
3. **Roth–Lempel Codes and the Extended Code $\mathcal{C}_2$ (Sections I, II.A, and III)**:
   Subset symmetric sums and $(n, m, \delta)$-sets, Roth–Lempel codes $RL(\boldsymbol{\alpha}, \delta, k, n+2)$ (bridged to `CodingTheory.rothLempelCode`) and Lemma 1 (MDS characterization via $(n, k-1, \delta)$-sets), Theorem 6 (the explicit representation $\mathcal{C}_2 = \overline{RL(\boldsymbol{\alpha}, \delta, k, n+2)}(\mathbf{u})$ via barycentric Lagrange nodal weights), and proofs that both $RL(\boldsymbol{\alpha}, \delta, k, n+2)$ and $\mathcal{C}_2$ are of non-Reed–Solomon type (`¬ CodingTheory.IsEquivalentReedSolomon`) whenever $4 \le k + 1 \le n$.
4. **Necessary and Sufficient Conditions for $\mathcal{C}_2$ to be MDS (Section IV)**:
   Explicit determinant formulas for the four non-Vandermonde $k \times k$ submatrix families $B_1, B_2, B_3, B_4$ of $G_2$ and Theorem 7 (the four-condition necessary and sufficient characterization for $\mathcal{C}_2$ to be an MDS code of non-Reed–Solomon type).
5. **Almost MDS, Parity-Check Matrix, and Near MDS Characterizations (Section V)**:
   Theorem 9 (the explicit $(n + 3 - k) \times (n + 3)$ parity-check matrix $H$ of $\mathcal{C}_2$), Theorems 8 and 10 (the necessary and sufficient conditions for $\mathcal{C}_2^\perp$ and $\mathcal{C}_2$ to be Almost MDS via `TauCeti.IsAMDS`, together with adjusted formulations and concrete counterexamples over $\mathrm{GF}(5)$ and $\mathrm{GF}(7)$ for two minor quantifier/sign discrepancies in Section V; see `## Formalization Notes`), and Corollary 11 (the Near MDS characterization via `TauCeti.IsNMDS`, with a concrete witness over $\mathrm{GF}(7)$).
6. **Covering Radii of Dual Roth–Lempel Codes, Optimally Extendable Codes, and Examples 1–7 (Sections IV and VI)**:
   Theorem 12 (determination of $\rho(RL(\boldsymbol{\alpha}, \delta, k, n+2)^\perp) = k$ and the deep hole $\mathbf{u}$ whenever $\mathcal{C}_2$ is MDS), Definition 4 and Theorem 13 (necessary and sufficient characterizations of when $GRS_3(\boldsymbol{\alpha}, \mathbf{1})$ is optimally extendable or almost optimally extendable under $[G : I_3]$), and complete verification of Examples 1–7 over canonical `GaloisField 2 2`, `ZMod 5`, `ZMod 7`, `GaloisField 2 3`, and `GaloisField 3 2` (including Example 1 uniqueness of $(\delta, \tau, \pi)$ and permutation equivalence to the displayed generator matrix, Example 3's 28 MDS triples and non-equivalent pair, Example 5's counterexample and parameter/locus repairs documented in `## Formalization Notes`, Example 6 over $\mathrm{GF}(9)$, Example 7's exact covering radii over $\mathrm{GF}(5)$, and non-vacuity witnesses for Theorem 13).

## Section-to-Module Mapping

| Paper Section (`arXiv:2401.03391v1`) | Lean 4 Module | Main Declarations |
|:--- |:--- |:--- |
| Section II.B (Homogeneous symmetric polynomials & generalized Vandermonde matrices, Lemma 2) | `Papers/arxiv_2401_03391/GeneralizedVandermonde.lean` | `homogSymNat`, `homogSymNat_eq_completeHomog`, `homogSymPoly`, `homogSymPoly_rec`, `weakCompositions`, `homogSymNat_eq_sum_weakCompositions`, `paperVandermonde`, `genVandermonde`, `genVandermonde_eq_transpose_matrix_genVandermonde`, `genVandermondeMatrixFactor`, `genVandermondeFactor`, `det_genVandermonde`, `det_genVandermonde_skip_last`, `det_genVandermonde_skip_two` |
| Section II.C (Linearly dependent extended codes, deep holes, Lemmas 3, 4, 5) | `Papers/arxiv_2401_03391/ExtendedCodes.lean` | `IsDeepHole`, `extendLinearMap`, `extendCode`, `extendCode_neg_one_eq_reindex_parityExtension`, `extendGeneratorMatrix`, `extendParityCheckMatrix`, `isGeneratorMatrix_extendGeneratorMatrix`, `isParityCheckMatrix_extendParityCheckMatrix`, `hammingMinDist_extendCode_eq_or_succ`, `isMDS_extendCode_iff_coveringRadius_and_isDeepHole`, `isEquivalentReedSolomon_of_extendCode` |
| Sections I, II.A, and III (Subset sums, Definition 2, Lemma 1, Roth–Lempel codes, Theorem 6, non-RS type) | `Papers/arxiv_2401_03391/RothLempel.lean` | `subsetSum`, `subsetPairProdSum`, `subsetSqSum`, `subsetHomogTwo`, `IsSumAvoidingSet`, `rothLempelMatrix`, `rothLempelCode`, `isPermutationEquivalent_rothLempelCode_codingTheory`, `isMDS_rothLempelCode_iff`, `c2Matrix`, `c2Code`, `nodalWeightVec`, `c2ExtensionVec`, `c2Code_eq_extendCode_rothLempelCode`, `not_isEquivalentReedSolomon_rothLempelCode`, `not_isEquivalentReedSolomon_c2Code` |
| Section IV (MDS characterization of $\mathcal{C}_2$, Theorem 7) | `Papers/arxiv_2401_03391/MDSCharacterization.lean` | `IsC2MDSCondition`, `c2SubmatrixB1`..`c2SubmatrixB4`, `det_c2SubmatrixB1`..`det_c2SubmatrixB4`, `isMDS_c2Code_iff`, `isMDS_c2Code_iff_isC2MDSCondition`, `isMDS_and_not_isEquivalentReedSolomon_c2Code_iff` |
| Section V (Dual AMDS Theorem 8, parity-check matrix Theorem 9, AMDS Theorem 10, NMDS Corollary 11) | `Papers/arxiv_2401_03391/NearMDSCharacterization.lean` | `c2SumA`, `c2SumB`, `c2ParityCheckMatrix`, `c2Matrix_mul_transpose_c2ParityCheckMatrix_eq_zero`, `linearIndependent_row_c2ParityCheckMatrix`, `isParityCheckMatrix_c2ParityCheckMatrix`, `isAMDS_euclideanDual_c2Code_iff`, `isAMDS_euclideanDual_c2Code_of_case1`, `isAMDS_euclideanDual_c2Code_of_case2`, `counterexample_thm8_dual_amds`, `isAMDS_c2Code_iff`, `isAMDS_c2Code_iff_compl`, `isAMDS_c2Code_of_case1`, `isAMDS_c2Code_of_case2_repaired`, `counterexample_thm10_amds_false_negative`, `counterexample_thm10_amds_false_positive`, `isNMDS_c2Code_iff`, `isNMDS_c2Code_zmod_seven_witness` |
| Section VI (Covering radius Theorem 12, extendable codes Definition 4, Theorem 13) | `Papers/arxiv_2401_03391/Applications.lean` | `coveringRadius_and_isDeepHole_euclideanDual_rothLempelCode`, `coveringRadius_and_isDeepHole_euclideanDual_rothLempelCode_of_isC2MDSCondition`, `identityExtendMatrix`, `identityExtendCode`, `IsExtendableAt`, `IsOptimallyExtendable`, `IsAlmostOptimallyExtendable`, `isOptimallyExtendable_grsVandermonde_three_iff`, `isAlmostOptimallyExtendable_grsVandermonde_three_iff`, `hammingMinDist_euclideanDual_identityExtendCode_grsVandermonde_three_eq_two_of_exists_zero` |
| Sections IV & VI (Examples 1–7 and Theorem 13 non-vacuity witnesses over canonical finite fields) | `Papers/arxiv_2401_03391/Examples.lean` | `exists_primitive_gf4`, `exists_primitive_gf8`, `exists_primitive_gf9`, `example1_isMDS_and_not_isEquivalentReedSolomon_gf4`, `example1_unique_params_gf4`, `example1_displayedMatrix`, `example1_isPermutationEquivalent_displayedMatrix_gf4`, `example2_isMDS_and_not_isEquivalentReedSolomon_zmod5`, `example3_isMDS_zmod7`, `example3_card_mds_triples_zmod7`, `example3_not_isMonomialEquivalent_zmod7`, `example4_1_isMDS_and_not_isEquivalentReedSolomon_gf8`, `example4_2_isMDS_gf8`, `example4_3_isMDS_and_not_isEquivalentReedSolomon_gf8`, `counterexample_example5_printed_not_isMDS`, `counterexample_example5_printed_gf8`, `example5_repaired_params_gf8`, `example5_repaired_locus_gf8`, `example6_coveringRadius_and_isDeepHole_gf9`, `example7_not_isMDS_zmod5`, `example7_coveringRadius_zmod5`, `isOptimallyExtendable_grsVandermonde_three_gf8`, `isAlmostOptimallyExtendable_grsVandermonde_three_zmod5` |
| Paper Umbrella | `Papers/arxiv_2401_03391.lean` | Re-exports all seven modules above under `namespace Papers.arxiv_2401_03391` |
