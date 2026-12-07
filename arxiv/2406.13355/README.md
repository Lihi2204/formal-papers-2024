# Formalization of *Linear codes in the folded Hamming distance and the quasi MDS property* (`arXiv:2406.13355v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Umberto Martínez-Peñas and Rubén Rodríguez-Ballesteros, *Linear codes in the folded Hamming distance and the quasi MDS property* (`arXiv:2406.13355v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external `megatheorem`s and no open-conjecture hypotheses.

## Formalization Notes

1. **Theorem 3 (`main.tex`, line 471, `arXiv:2406.13355v1`) — dimension subscript of the Euclidean dual of a generalized polynomial ideal code**
   - **Source statement**: For pairwise coprime monic polynomials $F_i(x) = (x - a_{i,1}) \cdots (x - a_{i,r}) \in \mathbb{F}_q[x]$ ($i \in [n]$) with disjoint root sets and $A_1, \ldots, A_n \in \mathrm{GL}_r(\mathbb{F}_q)$, the displayed identity writes the Euclidean dual of $\mathcal{C}^{PI}_k(F_1, \ldots, F_n; A_1, \ldots, A_n)$ as
     $$\mathcal{C}^{PI}_k(F_1, \ldots, F_n; A_1, \ldots, A_n)^\perp = \mathcal{C}^{PI}_k(F_1, \ldots, F_n; B_1, \ldots, B_n)$$
     for some $B_1, \ldots, B_n \in \mathrm{GL}_r(\mathbb{F}_q)$.
   - **Note**: Because $\mathcal{C}^{PI}_k(F_1, \ldots, F_n; A_1, \ldots, A_n) \subseteq \mathbb{F}_q^{rn}$ has $\mathbb{F}_q$-dimension $k$ (Theorem 2), its Euclidean dual has $\mathbb{F}_q$-dimension $rn - k$ rather than $k$ whenever $rn - k \neq k$. Consequently, the right-hand subscript must be $rn - k$ instead of $k$.
   - **Lean counterexample**: `Papers.arxiv_2406_13355.not_literal_theorem31_counterexample` in `Papers/arxiv_2406_13355/PolynomialIdeal.lean` instantiates the hypotheses over any field $L$ with $(2 : L) \neq 0$ (such as $\mathbb{F}_3$) with $n = 3$, $r = 1$, $k = 1$, $F_i(x) = x - i$, and $A_i = I_1$, proving that $\mathcal{C}^{PI}_1(F_1, F_2, F_3; A_1, A_2, A_3)^\perp$ has dimension $2$ while $\mathcal{C}^{PI}_1(F_1, F_2, F_3; B_1, B_2, B_3)$ has dimension $1$ for every $B \in \mathrm{GL}_1(L)^3$.
   - **Amended formalization**: `Papers.arxiv_2406_13355.foldedDual_genPolynomialIdealCode` and `Papers.arxiv_2406_13355.foldedDual_genPolynomialIdealCode_split` in `Papers/arxiv_2406_13355/PolynomialIdeal.lean` establish the duality identity with the corrected dimension subscript $rn - k$:
     $$\mathcal{C}^{PI}_k(F_1, \ldots, F_n; A_1, \ldots, A_n)^\perp = \mathcal{C}^{PI}_{rn - k}(F_1, \ldots, F_n; B_1, \ldots, B_n).$$

2. **Proposition 23 and Corollary 28 (`arXiv:2406.13355v1`) — strict inequality `k < r * n` for dually QMDS codes**
   - **Source statement**: Proposition 23 states $k \leq rn$, and Corollary 28 inherits $k \in [rn]$ from Definition 27.
   - **Note**: When $k = rn$, the code is the full ambient space $\mathbb{F}_q^{rn}$, so its Euclidean dual $\mathcal{C}^\perp = \bot$ is the zero code of dimension $0$, which is not QMDS (as `IsQMDS` requires $\mathcal{C}^\perp \neq \bot$).
   - **Amended formalization**: `exists_isDuallyQMDS`, `duallyQMDS_matrix_density`, `duallyQMDS_fullRank_matrix_density` (Proposition 23), `tendsto_duallyQMDS_density` (Corollary 24), and `isDuallyQMDS_genPolynomialIdealCode`, `isDuallyQMDS_genPolynomialIdealCode_split` (Corollary 28) in `Papers/arxiv_2406_13355/PolynomialIdeal.lean` tighten $k \leq rn$ to the strict inequality $k < r * n$.

## Source & Attribution

- **Title**: *Linear codes in the folded Hamming distance and the quasi MDS property*
- **Author(s)**: Umberto Martínez-Peñas, Rubén Rodríguez-Ballesteros
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2406.13355 (`arXiv:2406.13355v1`); arXiv cs.IT (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All formalizable compiled definitions, propositions, lemmas, theorems, corollaries, constructions, and examples in Sections 2–7 of `main.tex` (`arXiv:2406.13355v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Folded Hamming Metric, Isometries, and Quasi MDS Codes** (`Papers/arxiv_2406_13355/Defs.lean`, `MatrixCharacterization.lean`, `Subcodes.lean`):
   - Folded Hamming weight `w_F`, distance `d_F`, minimum distance, Euclidean duality on `Fin n → (Fin r → F)`, field-extension coordinate expansion and trace-dual basis compatibility (Proposition 3), classification of linear folded-Hamming isometries via block permutations and `GL_r(F)` (Proposition 4), and duality preservation under folded code equivalence (Definition 5, Corollary 6).
   - Singleton-type bounds (Proposition 7), quasi MDS (`QMDS`), folded MDS, and dually QMDS codes (Definitions 8 and 11), invariance under code equivalence (Proposition 13), self-duality of folded MDS codes (Proposition 9), the `d + d^⊥` dichotomy (Proposition 14), generator and parity-check block-rank characterizations (Proposition 15, Corollary 16), and the `[3, 3, 4, 2]` QMDS non-dually-QMDS example (Example 10).
   - Block projection, restriction `C^I`, null subcode `C(I)`, and shortening `C_I` (Definitions 18–19), QMDS and dually QMDS inheritance and dimension characterizations (Proposition 20, Theorem 1), and the `[3, 3, 4, 2]` restriction/shortening example (Example 21).

2. **Existence, Asymptotic Density, and Polynomial Ideal Codes** (`Papers/arxiv_2406_13355/PolynomialIdeal.lean`):
   - DeMillo–Lipton–Schwartz–Zippel zero-locus cardinality bound (Lemma 22), finite-field existence and lower-bound density of dually QMDS generator matrices (Proposition 23), and asymptotic density tending to `1` as `q → ∞` (Corollary 24).
   - Polynomial ideal codes and generalized polynomial ideal codes (Definition 27), dimension and QMDS property for pairwise coprime degree-`r` polynomials (Theorem 2), Euclidean duality with repaired dimension parameter `r * n - k` (Theorem 3; see `## Formalization Notes`), and the dually QMDS property for `1 ≤ k < r * n` (Corollary 28).

3. **Folded Weight Distributions and MacWilliams Equations** (`Papers/arxiv_2406_13355/WeightDistribution.lean`):
   - Folded Hamming weight distribution `A_j(C)` (Definition 30), closed-form weight distribution of dually QMDS codes (Theorem 4), MacWilliams equations in the folded Hamming distance (Theorem 5), mutual inversion of the integer binomial matrices `M_n` and `N_n` (Lemma 31), degrees-of-freedom representation of outer weights `A_j(C)` for `j > n - d^⊥` (Theorem 6), weight-distribution characterization of dually QMDS codes (Corollary 33), and the binary `[3, 3, 4, 2]` weight distribution comparison (Example 34).

4. **Long Quasi MDS Codes over Small Finite Fields** (`Papers/arxiv_2406_13355/LongCodes.lean`, `BinaryExamples.lean`):
   - Sphere-packing upper bound on block length `n` in terms of `d ≥ 3` and field size `q` for arbitrary linear or nonlinear codes (Theorem 7), and field-size bounds on `d`, `d^⊥`, and `n` for dually QMDS codes (Theorem 8).
   - QMDS inheritance for subcodes preserving `⌈k / r⌉` (Proposition 35), unrestricted-length distance-`2` QMDS subcodes (Corollary 36), the `[7, 2, 3, 6]` binary dually QMDS code (Example 38), the constant-weight `[2^{r+1} - 1, r, r + 1, 2^{r+1} - 2]` binary dually QMDS construction (Lemma 39, Construction 1, Theorem 9, Corollary 41), sharp binary length bounds for `d = n - 1` (Propositions 42 and 43), and the `[9, 2, 13, 3]` binary QMDS and `[6, 2, 5, 4]` binary dually QMDS codes exceeding MDS length bounds (Examples 44 and 45).

5. **Pseudo Arcs Geometric Correspondence** (`Papers/arxiv_2406_13355/PseudoArcs.lean`):
   - Pseudo arcs of type `[n, r, m, t]` and nondegeneracy (Definitions 46 and 49), bidirectional maps between pseudo arcs with chosen bases and folded linear codes with parity-check matrices (Definition 50), exact parameter correspondence `k = r * n - m` and `d = t + 1` (Theorem 10), pseudo-arc equivalence (Definition 52), equivalence preservation in both directions (Theorem 11), and the induced bijection between equivalence classes of `[n, r, k, d]` folded linear codes and nondegenerate `[n, r, r * n - k, d - 1]` pseudo arcs (Corollary 53).

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2406.13355.lean` | Sections 2–7 | Top-level re-export of all paper modules |
| `Papers/arxiv-2406.13355/Defs.lean` | Sections 2–3 | `foldedWeight`, `foldedDist`, `foldedMinDist`, `foldedDual`, `basisExpansion`, `isFoldedLinearIsometry_iff_exists_perm_gl`, `isFoldedEquivalent_foldedDual_iff`, `folded_singleton_bound_finrank`, `IsQMDS`, `IsFoldedMDS`, `IsDuallyQMDS` |
| `Papers/arxiv-2406.13355/MatrixCharacterization.lean` | Section 3 | `IsFoldedGeneratorMatrix`, `IsFoldedParityCheckMatrix`, `le_foldedMinDist_iff_forall_blockCols_gen_rank`, `isQMDS_iff_forall_blockCols_gen_rank`, `isFoldedMDS_foldedDual_iff`, `foldedMinDist_add_foldedDual_cases`, `example10Code` |
| `Papers/arxiv-2406.13355/Subcodes.lean` | Section 3 | `blockProj`, `blockRestrict`, `blockNullSubcode`, `blockShorten`, `IsQMDS.blockRestrict`, `IsQMDS.blockShorten_of_mul_lt`, `isDuallyQMDS_iff_forall_finrank_blockRestrict`, `IsDuallyQMDS.blockShorten`, `example23_finrank_blockRestrict` |
| `Papers/arxiv-2406.13355/PolynomialIdeal.lean` | Section 4 | `schwartzZippel_ncard_zeroLocus`, `duallyQMDS_matrix_density`, `tendsto_duallyQMDS_density`, `genPolynomialIdealCode`, `isQMDS_genPolynomialIdealCode`, `foldedDual_genPolynomialIdealCode`, `not_literal_theorem31_counterexample`, `isDuallyQMDS_genPolynomialIdealCode` |
| `Papers/arxiv-2406.13355/WeightDistribution.lean` | Section 5 | `foldedWeightDist`, `IsDuallyQMDS.foldedWeightDist_eq`, `folded_macWilliams_equations`, `binomialInvMatrix_mul_binomialCoeffMatrix`, `foldedWeightDist_eq_of_ge_sub_dual_dist`, `isDuallyQMDS_iff_foldedWeightDist_eq`, `four_le_foldedWeightDist_example10Code_two` |
| `Papers/arxiv-2406.13355/LongCodes.lean` | Section 6 | `length_le_of_hammingMinDist_eq`, `IsDuallyQMDS.length_le_of_dvd`, `IsQMDS.of_subcode`, `binaryLongCode`, `isDuallyQMDS_binaryLongCode`, `example47Code` |
| `Papers/arxiv-2406.13355/BinaryExamples.lean` | Section 6 | `length_le_two_pow_sub_one_of_isQMDS_binary`, `length_le_of_isDuallyQMDS_binary_of_add_two_le`, `example55Code`, `example56Code` |
| `Papers/arxiv-2406.13355/PseudoArcs.lean` | Section 7 | `IsPseudoArc`, `IsNondegeneratePseudoArc`, `codeOfPseudoArcBasis`, `pseudoArcOfParityMatrix`, `isPseudoArc_codeOfPseudoArcBasis_params`, `isPseudoArc_pseudoArcOfParityMatrix`, `IsPseudoArcEquivalent`, `foldedCodePseudoArcEquiv` |
