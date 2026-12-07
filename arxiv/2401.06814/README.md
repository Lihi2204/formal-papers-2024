# Operad Structure of Poset Matrices (`arXiv:2401.06814v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Operad Structure of Poset Matrices* (`arXiv:2401.06814v1`, submitted
2024-01-11) by Arnauld Mesinga Mwafise, Gi-Sang Cheon, Hong Joon Choi, and Samuele Giraudo.

## Scope & Verification

All definitions, constructions, lemmas, theorems, corollaries, examples, and remarks in the
compiled source `main.tex` are formalized inside
`namespace Papers.arxiv_2401_06814` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero additional axioms or conditional conjecture
hypotheses.

Where a literal compiled statement requires sharpened hypotheses or an additional boundary or
structural condition to hold mathematically, the formalization proves both the sharp repaired
statement and an explicit compiling counterexample on genuine poset matrices; see
[Formalization Notes](#formalization-notes) for exact source locations and declarations. In Definition 1.1,
the nonempty separation subset $\alpha \subseteq [n]$ is taken to be
proper ($\alpha \ne [n]$), matching graph connectedness of the Hasse diagram.

## Module Structure

| Module | Contents & Source Correspondence |
| :--- | :--- |
| [`Papers/arxiv_2401_06814.lean`](Papers/arxiv_2401_06814/) | Top-level umbrella re-exporting all six formalization modules |
| [`Papers/arxiv_2401_06814/PosetMatrix.lean`](Papers/arxiv_2401_06814/PosetMatrix.lean) | Section 1 (Eq. (1), Definition 1.1) & Section 2 (Eqs. (2)–(3) and (5), Lemma 2.4, Example 2.5, Definitions 2.16–2.17): nonsymmetric set operads, natural partial orders, poset matrices, forbidden diagonal-corner characterization, finite Szpilrajn / Dean–Keller representation, permutation equivalence, subposet matrices, connectivity, block slices, Kronecker replications, and minimal/maximal criteria |
| [`Papers/arxiv_2401_06814/BoxOperad.lean`](Papers/arxiv_2401_06814/BoxOperad.lean) | Section 2 (Eq. (4), Theorem 2.1, Theorem 2.2 & Eq. (6), Corollary 2.3): general $3 \times 3$ block partial composition, the seven constant-block insertions and sharpness of the eighth pattern, the modular / box nonsymmetric set operad $\square_i$, and constant-slice specializations with the Corollary 2.3(e) repair and counterexample |
| [`Papers/arxiv_2401_06814/MinMaxOperads.lean`](Papers/arxiv_2401_06814/MinMaxOperads.lean) | Section 2 (Theorem 2.6, Theorem 2.7, Theorem 2.8, Example 2.9, Remark 2.10): minimal-element and maximal-element grafting nonsymmetric set operads, simultaneous min-max partial composition, pairwise distinctness of the three operads, and non-associativity of simultaneous min-max composition |
| [`Papers/arxiv_2401_06814/Connectivity.lean`](Papers/arxiv_2401_06814/Connectivity.lean) | Section 2 (Theorem 2.11, Lemma 2.12, Theorem 2.13, Example 2.14, Binary Pascal poset matrices & Corollary 2.15): connectivity invariance under $\square_i$, constant-block decompositions of disconnected poset matrices, subposet-matrix and autonomous-interval characterizations of $\square_i$, Lucas mod-2 characterization of binary Pascal matrices, Boolean lattice isomorphism, universal embedding, and recursive Pascal decomposition |
| [`Papers/arxiv_2401_06814/SmallOrdersAndInvariance.lean`](Papers/arxiv_2401_06814/SmallOrdersAndInvariance.lean) | Subsection 2.1 & Section 2 (Theorem 2.19, Examples 2.20, 2.22, 2.24, Remarks 2.21, 2.23, 2.25, Theorem 2.26, Examples 2.27, 2.29, Remarks 2.28, 2.30): all 21 explicit operad constructions of $3 \times 3$ and $4 \times 4$ poset matrices with pairwise non-equivalence, completeness up to permutation equivalence, and $\square_i$-indecomposability of the $4 \times 4$ fence poset; insertion-position invariance for totally connected and totally disconnected subposets |
| [`Papers/arxiv_2401_06814/Duality.lean`](Papers/arxiv_2401_06814/Duality.lean) | Section 3 (Lemma 3.1, Theorem 3.2, Corollary 3.3, Example 3.4, Theorem 3.5, Definition 3.6, Example 3.7, Remark 3.8, Theorem 3.9, Examples 3.10 & 3.12, Remarks 3.11 & 3.13): backward identity matrix $E$, flip-transpose duality $A^* = E A^T E$, order-dual poset isomorphism, submatrix and Kronecker-slice duality, operad duality, central-index self-duality, semi-equiduality, and semi-equiduality under totally connected insertions |

## Key Formalized Results

* **Operad Structures (`BoxOperad.lean`, `MinMaxOperads.lean`)**:
  `posetBoxOperad` ($\square_i$, Theorem 2.2), `posetComp01Operad` (minimal-element grafting,
  Theorem 2.6), and `posetComp10Operad` (maximal-element grafting, Theorem 2.7) are proved to be
  three pairwise distinct nonsymmetric set operads (`posetBoxOperad_ne_posetComp01Operad`,
  `posetBoxOperad_ne_posetComp10Operad`, `posetComp01Operad_ne_posetComp10Operad`), whereas
  `posetComp11` preserves poset matrices (Theorem 2.8) but fails sequential associativity
  (`posetComp11_not_assoc`, `not_forall_posetComp11_assoc`).
* **Connectivity, Factorizations, and Pascal Matrices (`Connectivity.lean`)**:
  `isDisconnectedPosetMatrix_posetBox_iff` (Theorem 2.11), `exists_isPermEquivalent_posetIns000_of_isDisconnected`
  (Lemma 2.12), `eq_posetBox_iff_autonomous_interval` (Theorem 2.13),
  `binaryPascalPoset_two_pow_orderIso_finset`, `exists_orderEmbedding_binaryPascalMatrix`, and
  `binaryPascalPosetMatrix_eq_posetBox` (Corollary 2.15).
* **Small Orders and Insertion Invariance (`SmallOrdersAndInvariance.lean`)**:
  `exists_isPermEquivalent_sec21_order3`, `exists_isPermEquivalent_sec21_order4`,
  `conn4_10_not_posetBox`, `posetBox_eq_of_interval_totallyConnected` (Theorem 2.19), and
  `posetBox_eq_of_interval_totallyDisconnected` (Theorem 2.26).
* **Duality and Semi-Equiduality (`Duality.lean`)**:
  `flipTranspose_eq_mul`, `PosetMatrix.dualPosetOrderIso`, `flipTranspose_submatrixFinset` and
  `flipTranspose_repRowLeft` / `flipTranspose_repColBelow` (Lemma 3.1), `dual_posetBox` and
  `dual_posetComp01` (Theorem 3.2), `isSelfDual_posetBox_iff_of_rev_eq` (Corollary 3.3),
  `posetComp10_rev_eq_dual_posetComp01_dual` (Theorem 3.5), and
  `isSemiEquidual_posetBox_of_interval_totallyDisconnected` (Theorem 3.9).

## Source & Attribution

- **Title**: *Operad Structure of Poset Matrices*
- **Author(s)**: Arnauld Mesinga Mwafise, Gi-Sang Cheon, Hong Joon Choi, Samuele Giraudo
- **Copyright**: Copyright © 2024 Arnauld Mesinga Mwafise, Gi-Sang Cheon, Hong Joon Choi, Samuele Giraudo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.06814 (`arXiv:2401.06814v1`, submitted 2024-01-11); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This section records compiled mathematical statements in *Operad Structure of Poset Matrices*
(`arXiv:2401.06814v1`, submitted 2024-01-11; `main.tex`) that do not
hold verbatim under the paper's standing assumptions, together with the compiling counterexamples
and sharp repaired statements formalized in `Papers.arxiv_2401_06814`.

1. **Corollary 2.3(e)** (`main.tex` lines 448–449).
   Under $A[\beta_i \mid \alpha_i] = \mathbb{O}_{n-i, i-1}$, the preprint states that
   $u_i = (1, \ldots, 1)$ and $v_i = (1, \ldots, 1)^T$ imply
   $A \square_i B = A \circ^{000}_i B$. For interior indices $1 < i < n$, transitivity of $A$
   contradicts $A[\beta_i \mid \alpha_i] = \mathbb{O}$ whenever $u_i$ and $v_i$ are all-ones; at
   boundary indices $i = 1$ or $i = n$, the hypothesis holds vacuously on the empty slice while the
   nonempty slice replicates $1$s rather than $0$s.
   - **Counterexample**: `Papers.arxiv_2401_06814.counterexample_cor23e` in `BoxOperad.lean`
     ($A = B = C_2$, $i = 1$).
   - **Repair**: Replacing the slice hypotheses by $u_i = (0, \ldots, 0)$ and
     $v_i = (0, \ldots, 0)^T$ yields $A \square_i B = A \circ^{000}_i B$
     (`Papers.arxiv_2401_06814.posetBox_eq_posetIns000`).

2. **Theorem 2.11** (`main.tex` lines 769–771).
   The unrestricted equivalence "$A \square_i B$ is disconnected for all $i$ if and only if $A$ is
   disconnected" fails when $A = [1] \in \mathcal{PM}(1)$ (which is connected) and $B$ is
   disconnected, since $[1] \square_1 B = B$.
   - **Counterexample**: `Papers.arxiv_2401_06814.counterexample_thm211` in `Connectivity.lean`
     ($A = [1]$, $B = I_2$).
   - **Repair**: For all $n \ge 1, m \ge 1$, $A \square_i B$ is disconnected if and only if either
     $A$ is disconnected or both $n = 1$ and $B$ is disconnected
     (`Papers.arxiv_2401_06814.isDisconnectedPosetMatrix_posetBox_iff`). Consequently, the
     equivalence holds whenever $n \ge 2$ (`isDisconnectedPosetMatrix_posetBox_iff_of_two_le`,
     `forall_isDisconnectedPosetMatrix_posetBox_iff_of_two_le`) or $B$ is connected
     (`isDisconnectedPosetMatrix_posetBox_iff_of_connected_right`).

3. **Lemma 2.12** (`main.tex` lines 773–820).
   Both inclusions of the literal matrix-set equality
   $D_n = P_{010} \cup P_{000} \cup P_{001} \cup P_{100}$ fail without further conditions:
   - ($\supseteq$) At boundary insertion indices where $A_{11}$ (for $\circ^{001}_1$) or $A_{22}$
     (for $\circ^{100}_r$) is empty, the resulting matrix can be connected:
     $C_2 \circ^{001}_1 C_2 = C_3$ and $C_2 \circ^{100}_2 C_2 = C_3$.
   - ($\subseteq$) Disconnected poset matrices whose connected components are interleaved in the
     natural labeling cannot be obtained by any of the constant-block insertions
     $\circ^{uwv}_i$ ($r \ge 2, s \ge 1$) as a literal matrix equality.
   - **Counterexamples**: `Papers.arxiv_2401_06814.counterexample_lem212_boundary_001`,
     `counterexample_lem212_boundary_100`, and `counterexample_lem212_literal_subset`
     (using the $4 \times 4$ matrix `interleavedDisconn4` with components $\{1, 3\}$ and
     $\{2, 4\}$) in `Connectivity.lean`.
   - **Repair**: Under the non-empty boundary-block conditions ($r \ge 2$ for $\circ^{010}$ and
     $\circ^{000}$; $i \ge 2$ for $\circ^{001}$; $i < r$ for $\circ^{100}$, and $s \ge 1$), all
     four operations produce disconnected matrices (`isDisconnectedPosetMatrix_posetIns010`,
     `isDisconnectedPosetMatrix_posetIns000`, `isDisconnectedPosetMatrix_posetIns001`,
     `isDisconnectedPosetMatrix_posetIns100`). Conversely, every block-diagonal matrix lies in
     the image of $\circ^{000}$ (`blockDiag_heq_posetIns000`), and every disconnected poset matrix
     is permutation-equivalent to a matrix in the image of $\circ^{000}$
     (`exists_isPermEquivalent_posetIns000_of_isDisconnected`).

4. **Theorem 2.13** (`main.tex` lines 824–834).
   While $C_{n+m-1} = A \square_i B$ implies that $A$ and $B$ are subposet matrices of $C_{n+m-1}$
   (`isSubposetMatrix_left_posetBox`, `isSubposetMatrix_right_posetBox`), the converse fails: being
   subposet matrices of sizes $n, m \ge 2$ does not force $C_{n+m-1}$ to decompose as $A \square_i B$.
   - **Counterexamples**: `Papers.arxiv_2401_06814.counterexample_thm213_converse` ($3 \times 3$
     matrix $C_2 \sqcup C_1$ with $A = C_2, B = I_2$) and
     `counterexample_thm213_converse_connected` (connected $4 \times 4$ fence matrix `fenceN4` with
     $A = \wedge_3, B = C_2$) in `Connectivity.lean`.
   - **Repair**: $C = A \square_i B$ holds if and only if $[i, i + m)$ is a contiguous autonomous
     interval of $C$ whose induced subposet matrix is $B$ and whose quotient subposet matrix is $A$
     (`Papers.arxiv_2401_06814.eq_posetBox_iff_autonomous_interval`).

5. **Definition 2.16** (`main.tex` line 1685).
   The definition of a *totally connected* poset matrix prints "$a_{i,j} = 1$ for all $i \in [n]$
   whenever $i \le j$". Since poset matrices are lower triangular ($a_{i,j} = 0$ for $i < j$), no
   poset matrix of size $n \ge 2$ satisfies this printed inequality.
   - **Witness**: `Papers.arxiv_2401_06814.not_forall_apply_eq_one_of_le` in `PosetMatrix.lean`.
   - **Repair**: Reversing the inequality to $j \le i \implies a_{i,j} = 1$ matches lower
     triangularity and all subsequent examples (`Papers.arxiv_2401_06814.IsTotallyConnected`).

6. **Theorem 2.19(3)** (`main.tex` line 1702).
   For an interior totally connected interval $\alpha = \{d, \ldots, k\}$ ($1 < d < k < n$), the
   printed hypothesis on $D := A[\{k, \ldots, n\} \mid \{1, \ldots, k - 1\}]$ constrains neither
   the rows $\{d, \ldots, k - 1\}$ over columns $\{1, \ldots, d - 1\}$ nor the columns
   $\{d, \ldots, k\}$ over rows $\{k + 1, \ldots, n\}$, and does not guarantee
   $A \square_i B = A \square_r B$ for $i, r \in \alpha$.
   - **Counterexample**: `Papers.arxiv_2401_06814.counterexample_thm219_part3` in
     `SmallOrdersAndInvariance.lean` (connected $4 \times 4$ matrix $A$, $B = C_2$,
     $\alpha = \{2, 3\}$, where $A \square_2 B \ne A \square_3 B$).
   - **Repair**: Requiring equal rows in $A[\alpha \mid \{1, \ldots, d - 1\}]$ and equal columns
     in $A[\{k + 1, \ldots, n\} \mid \alpha]$ yields $A \square_i B = A \square_r B$ for all
     $i, r \in \alpha$ (`Papers.arxiv_2401_06814.thm219_part3_repaired`, proved uniformly via
     `posetBox_eq_of_interval_totallyConnected`).

7. **Theorem 2.26(3)** (`main.tex` line 1870).
   The interior-interval part for totally disconnected subposets carries the same submatrix-range
   omission as Theorem 2.19(3).
   - **Counterexample**: `Papers.arxiv_2401_06814.counterexample_thm226_part3` in
     `SmallOrdersAndInvariance.lean` ($4 \times 4$ matrix $A$, $B = I_2$, $\alpha = \{2, 3\}$,
     where $A \square_2 B \ne A \square_3 B$).
   - **Repair**: Requiring equal rows in $A[\alpha \mid \{1, \ldots, d - 1\}]$ and equal columns
     in $A[\{k + 1, \ldots, n\} \mid \alpha]$ yields $A \square_i B = A \square_r B$ for all
     $i, r \in \alpha$ (`Papers.arxiv_2401_06814.thm226_part3_repaired`, proved uniformly via
     `posetBox_eq_of_interval_totallyDisconnected`).

8. **Corollary 3.3** (`main.tex` lines 2029–2031).
   The unrestricted equivalence "$A \square_i B$ is self-dual if and only if $A$ and $B$ are
   self-dual" fails in both directions at non-central insertion indices $i \ne n - i + 1$ (both
   for matrix self-duality $M^* = M$ and up to poset order-isomorphism), because
   $(A \square_i B)^* = A^* \square_{n-i+1} B^*$.
   - **Counterexamples**: `Papers.arxiv_2401_06814.counterexample_cor33_mpr` ($A = C_2, B = I_2,
     i = 1$: both $A$ and $B$ are self-dual while $A \square_1 B$ is not self-dual even up to
     poset isomorphism) and `counterexample_cor33_mp` ($A = \vee_3 \sqcup C_1, B = \wedge_3,
     i = 4$: $A \square_4 B = \vee_3 \sqcup \wedge_3$ is strictly self-dual while neither $A$ nor
     $B$ is self-dual even up to poset isomorphism) in `Duality.lean`.
   - **Repair**: At the central insertion index $2i = n + 1$ (0-indexed `i.rev = i`, with $m \ge 1$),
     $A \square_i B$ is self-dual if and only if $A$ and $B$ are self-dual
     (`Papers.arxiv_2401_06814.isSelfDual_posetBox_iff_of_rev_eq`).

9. **Theorem 3.9(2) and (3)** (`main.tex` lines 2216–2217).
   - Part (2) assumes only $k \ge 2$ for $\alpha = \{k, \ldots, n\}$, omitting $k < n$. When
     $k = n$, the interval $\alpha = \{n\}$ has size $1$, and if $A = B = C_2$ then
     $A \square_2 B = C_3$ has no disconnected subposet matrix, so it is not semi-equidual to
     itself.
   - Part (3) carries the same submatrix-range omission on $D$ as Theorems 2.19(3) and 2.26(3):
     $A \square_d B$ and $A \square_k B$ need not even have the same total number of $1$-entries,
     which is invariant under semi-equiduality (`IsSemiEquidual.sum_eq`).
   - **Counterexamples**: `Papers.arxiv_2401_06814.counterexample_thm39_part2_kn`
     ($A = B = C_2, k = n = 2$) and `counterexample_thm39_part3` ($4 \times 4$ matrix
     `thm39Part3CounterexampleA`, $B = C_2, \alpha = \{2, 3\}$, giving $8 \ne 7$ total $1$-entries)
     in `Duality.lean`.
   - **Repairs**: Adding $k < n$ repairs Part (2) (`Papers.arxiv_2401_06814.thm39_part2_repaired`),
     and requiring equal rows in $A[\alpha \mid \{1, \ldots, d - 1\}]$ and equal columns in
     $A[\{k + 1, \ldots, n\} \mid \alpha]$ repairs Part (3) (`thm39_part3_repaired`, both derived
     from `isSemiEquidual_posetBox_of_interval_totallyDisconnected`).
