# Classification of Certain Regular Subalgebras of $\mathfrak{sl}(n, \mathbb C)$ up to Conjugacy

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Shreya Dhar, *Classification of Certain Regular Subalgebras of $\mathfrak{sl}(n, \mathbb C)$ up to Conjugacy* (`arXiv:2406.17833`).

## Scope & Verification

All definitions, lemmas, corollaries, and classification theorems from Sections 1–4 of `arXiv:2406.17833` are formalized inside `namespace Papers.arxiv_2406_17833` on canonical `Mathlib` carriers:

- ambient Lie algebra: `LieAlgebra.SpecialLinear.sl (Fin n) ℂ`
- subalgebras: `LieSubalgebra ℂ (sl (Fin n) ℂ)`
- conjugacy group: `Matrix.SpecialLinearGroup (Fin n) ℂ` acting via `LieAlgebra.SpecialLinear.slConjLieEquiv`
- algebraic invariants: `LieAlgebra.derivedSeries`, `LieModule.lowerCentralSeries`, `LieAlgebra.center`, `Matrix.rank`, `IsNilpotent`, and `Module.finrank`.

Every theorem is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms and zero `sorry`. Where a compiled claim or proof step in `arXiv:2406.17833` does not hold as stated, the sharp corrected theorem is proved in the main modules and an explicit genuine-carrier counterexample in $\mathfrak{sl}(n, \mathbb C)$ is proved in `Papers/arxiv-2406.17833/Errata.lean` and documented in `## Formalization Notes`.

## Module Map

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv-2406.17833/Defs.lean` | §§1, 2.1 | Standard upper-triangular basis (`eMat`, `hMat`, `hSimple`), Lie bracket identities (`Lie 1`–`Lie 3`), Borel/nilpotent/Cartan subalgebras (`upperSL`, `strictlyUpperSL`, `diagSL`), `corootCoord`, and exact dimensions. |
| `Papers/arxiv-2406.17833/RegularSubalgebras.lean` | §1 | Regular subalgebra constructors (`mkRegularDiag`, `mkStdRegular`, `IsStdRegular`), star-matrix support (`starSupport`), coordinate subspaces (`coordSubspace`, `rowCoordSubspace`), $\mathrm{SL}(n, \mathbb C)$-conjugacy (`slConj`, `IsSLConjugate`), and signed permutation matrices (`signedPermSL`). |
| `Papers/arxiv-2406.17833/Invariants.lean` | §§2.2–2.4, 3 | Bracket-closure lemmas (`nilpotent_removal_dim_bound`, `nilpotent_removal_tight`, `remove_off_diagonal`, `remove_or_add_hSimple`), conjugacy invariants (`nilpotentDim`, `commutatorSub`, `derivedTerm`, `lcsTerm`, `maxMatrixRank`, `minMatrixRank`, `colRank`, `rowRank`, `centerSub`, `maxAdRank`, `minAdRank`), and Section 2.4 matrix-entry conjugacy lemmas. |
| `Papers/arxiv-2406.17833/StarPowers.lean` | §2.1 | Star-matrix multiplication (`supportMul`), linear powers (`supportPow`), and squaring powers (`supportSqPow`) matching `[N, N]`, `lcsTerm N k`, and `derivedTerm N k` for nilpotent regular subalgebras. |
| `Papers/arxiv-2406.17833/ActionRanks.lean` | §§1, 2.3, 3–4 | Coordinate row/column support formulas for `leftActionSpace`, `rightActionSpace`, `colRank`, and `rowRank` of `mkStdRegular`, plus one-step support recurrences for `supportPow`. |
| `Papers/arxiv-2406.17833/Normalizers.lean` | §§3, 4.1 | Lower central series classification of codimension-1 nilpotent algebras (`isSLConjugate_nilpWithoutE_iff`), upper-triangular normalizer of `strictlyUpperSL n`, parabolic normalizer of `nilpWithoutE i`, and sharp conjugacy criteria for regular subalgebras with full or codimension-1 nilpotent part. |
| `Papers/arxiv-2406.17833/CodimOne.lean` | §4.1 | Complete enumeration ($2(n - 1)$ subalgebras in families $L_{i,i+1}$ and $L_i$) and singleton conjugacy-class classification of codimension-1 standard regular subalgebras (`codimOne_conjugacy_classification`, `card_codimOne_conjugacyClasses`, `codimOne_complete_classification`). |
| `Papers/arxiv-2406.17833/CodimTwo.lean` | §4.2 | Enumeration, exact cardinalities (total $2n^2 - 3n - 1$ for $n \ge 2$), and cross-family separation of the codimension-2 families $P_{ij}$, $M_{ij}$, $N_{ij}$, $N_{R_i}$, and $N_{C_i}$. |
| `Papers/arxiv-2406.17833/CodimTwoClass.lean` | §4.2 | Lower central series column/row action ranks, signed-permutation conjugacies $N_{C_i} \sim N_{i,i+1} \sim N_{R_i}$, complete nilpotent classification (`codimTwo_nilpotent_conjugacy_classification`), and complete codimension-2 conjugacy classification (`codimTwo_conjugacy_classification`). |
| `Papers/arxiv-2406.17833/DimTwo.lean` | §4.3 | Enumeration of all 2-dimensional standard regular subalgebras into the 9 families ($A_1$–$A_3$, $B_1$–$B_4$, $C_1$–$C_2$) and 11 subfamilies, exact `Finset` cardinalities, and $A$/$B$/$C$ type separation via `nilpotentDim`. |
| `Papers/arxiv-2406.17833/DimTwoClass.lean` | §4.3 | Exact `(colRank, rowRank)` invariants, internal signed-permutation conjugacies, pairwise separation within the $A$, $B$, and $C$ families, and the complete 9-class classification for $n \ge 4$ (`dimTwo_conjugacy_classification`, `card_dimTwo_conjugacyClasses`, `dimTwo_complete_classification`). |
| `Papers/arxiv-2406.17833/CodimK.lean` | §4.4 | Codimension-$k$ diagonal ($D_i$), row ($R_j$), and column ($C_m$) nilpotent algebras, explicit $(k + 1)$-cycle conjugacy $C_i \sim R_i$, all six column/row action lemmas, commutator supports and uniform gap $\dim [R_i, R_i] = \dim [D_i, D_i] + (k - 2)$ for $k \ge 2$, and full classification for $k = 1$, $k = 2$, and $k \ge 3$. |
| `Papers/arxiv-2406.17833/Errata.lean` | §§1–4 | Compiling genuine-carrier counterexamples in $\mathfrak{sl}(n, \mathbb C)$ for all source discrepancies logged in `## Formalization Notes`. |
| `Papers/arxiv-2406.17833.lean` | All | Root module re-exporting all modules of the formalization. |

## Conventions

- Matrix indices in Lean are `0`-indexed (`Fin n`, with simple roots indexed by `Fin (n - 1)`), corresponding to `1`-indexed $\{1, \dots, n\}$ and $\{1, \dots, n - 1\}$ in `arXiv:2406.17833`.
- Codimension-$k$ nilpotent algebras ($k \ge 1$) are indexed by `i : Fin (n - k)`.

## Formalization Notes

The notes below record mathematical discrepancies found in the compiled LaTeX source of Shreya Dhar, *Classification of Certain Regular Subalgebras of $\mathfrak{sl}(n, \mathbb C)$ up to Conjugacy* (`arXiv:2406.17833`, `main.tex`), together with the compiling genuine-carrier counterexamples in `Papers/arxiv-2406.17833/Errata.lean` and the sharp amended theorems proved in this formalization.

---

### 1. Dimension of the Borel Subalgebra ($|E| + |H|$) and Off-by-1 Bounds

- **Source location**: `arXiv:2406.17833`, Section 2.2 Lemma `lemma 1` (`main.tex`, lines 117, 121–122), Section 4.1 Theorems `full classification` and `complete class of one less than full` (`main.tex`, lines 444, 451, 486), and Section 4.2 Theorems `subalgebras of 2 dimension less` and `complete class of subalgebras of 2 dimension less` (`main.tex`, lines 498, 586).
- **Note**: The paper writes $|H| + |E| = \frac{n(n+1)}{2}$, yielding the tight bound $\dim L \le \frac{n(n+1)}{2} - j + i$ in Lemma `lemma 1`, dimension $\frac{n(n+1)}{2} - 1$ for codimension-1 regular subalgebras, and dimension $\frac{n(n+1)}{2} - 2$ for codimension-2 regular subalgebras. In $\mathfrak{sl}(n, \mathbb C)$, $|E| = \frac{n(n-1)}{2}$ and $|H| = n - 1$, so for $n \ge 1$ the full upper-triangular Borel subalgebra has dimension $\frac{n(n+1)}{2} - 1$; consequently, the tight bound in Lemma `lemma 1` is $\frac{n(n+1)}{2} - 1 - (j - i)$, codimension-1 subalgebras have dimension $\frac{n(n+1)}{2} - 2$, and codimension-2 subalgebras have dimension $\frac{n(n+1)}{2} - 3$.
- **Counterexample**: `erratum_borel_dim_off_by_one` (`Errata.lean`): at $n = 2$, $\dim(\mathfrak{b}_2) = 2 \ne 3 = \frac{2 \cdot 3}{2}$, and the codimension-1 subalgebra `algWithoutE 0` has dimension $1 \ne 2 = \frac{2 \cdot 3}{2} - 1$.
- **Formalization**: `finrank_upperSL_eq` (`Defs.lean`), `nilpotent_removal_dim_bound` and `nilpotent_removal_tight` (`Invariants.lean`), and the exact codimension formulations in `CodimOne.lean` and `CodimTwo.lean`.

---

### 2. Derived Series vs. Lower Central Series in Star-Power Action Lemmas

- **Source location**: `arXiv:2406.17833`, Section 4.1 Lemma `Nilpotent inductive classification` (`main.tex`, lines 455–459) and Section 4.2 Lemmas `N-ij classification`, `R_i conjugation`, and `C_i conjugation` (`main.tex`, lines 521–549).
- **Note**: Section 2.1 Observation `multiplication by star matrix` (`main.tex`, line 111) correctly observes that the $k$-th term of the derived series of a nilpotent regular subalgebra $N$ corresponds to the star-matrix power $N^{2^k}$. However, the inductive lemmas in Sections 4.1 and 4.2 identify the linear matrix powers $T_{i,i+1}^{n-i}$, $\mathcal{N}_{i,j}^{n-j}$, and $\mathcal{N}_{i,j}^i$ with the $(n-i)$-th / $(n-j)$-th / $i$-th terms of the *derived series* rather than the *lower central series*. For $n = 5$, the $3$-rd derived term has star support $S^{2^3} = S^8 = \emptyset$, so its column rank vanishes identically and does not separate $N_{1,2}$ from $N_{2,3}$.
- **Counterexample**: `erratum_derivedTerm_vs_lcsTerm` (`Errata.lean`): at $n = 5$, for 0-indexed $i = 1$ (1-indexed $i = 2$, $n - i = 3$) and $j = 0 < i$, both `derivedTerm (nilpWithoutE i) 3` and `derivedTerm (nilpWithoutE j) 3` have `colRank = 0`, whereas `lcsTerm (nilpWithoutE i) 2` and `lcsTerm (nilpWithoutE j) 2` have `colRank = 1` and `colRank = 2`, respectively.
- **Formalization**: Both exact star-power identities (`derivedTerm_mkStdRegular_nilpotent` for $N^{2^k}$ and `lcsTerm_mkStdRegular_nilpotent` for $N^{k+1}$) are proved in `StarPowers.lean`, and the inductive rank separations are proved for `lcsTerm` in `Normalizers.lean`, `CodimTwoClass.lean`, and `CodimK.lean`.

---

### 3. Diagonal-Only Conjugation of $H_k$ and Center Containment

- **Source location**: `arXiv:2406.17833`, Section 3 Corollaries `full E, H center` and `one less than full E`, and Lemma `H_i exact conjugation` (`main.tex`, lines 200–221).
- **Note**: The statements assert that if $A \in \mathrm{SL}(n, \mathbb C)$ conjugates $L = \mathrm{span}(E \cup \{H_{i_1}, \dots, H_{i_k}\})$ (or with $E \setminus \{E_{m,m+1}\}$) to $M$, then $A H_{i_1} A^{-1}$ lies in $\mathrm{span}(H_1, \dots, H_{n-1})$ (and in particular $H_k$ can only conjugate to some $H_{ij} = E_{ii} - E_{jj}$), with proofs invoking $C(M) \subset \mathrm{span}(H_1, \dots, H_{n-1})$. In fact, $H_k$ is not central in $L$ when $E \subseteq L$, and conjugating $L$ by an upper-triangular unipotent element of its normalizer adds strictly upper-triangular nilpotent terms to $A H_k A^{-1}$.
- **Counterexamples**:
  - `erratum_slConj_hSimple_not_diag_full` (`Errata.lean`): at $n = 2$, $g = I + E_{0,1} \in \mathrm{SL}(2, \mathbb C)$ conjugates `upperSL 2` onto itself, yet `slConj g (hSimple 0) ∉ diagSL 2` (its $(0, 1)$-entry is $-2$) and `hSimple 0 ∉ centerSub (upperSL 2)`.
  - `erratum_slConj_hSimple_not_diag_codimOne` (`Errata.lean`): at $n = 3$, $g = I + E_{0,2} \in \mathrm{SL}(3, \mathbb C)$ conjugates `algWithoutE 0` onto itself, yet `slConj g (hSimple 0) ∉ diagSL 3`.
- **Formalization**: The conjugation invariants hold for the diagonal projection `diagPart (slConj g X)` (equivalently, modulo the nilpotent ideal `strictlyUpperSL n`), proved in `diagPart_slConj_eq_of_conj_full` and `diagPart_slConj_of_conj_nilpWithoutE` (`Normalizers.lean`).

---

### 4. Parabolic Normalizer and $H_{pq}$-Conjugacy for Codimension-1 Nilpotent Part

- **Source location**: `arXiv:2406.17833`, Section 3.2 Lemmas `conjugacy when p is not equal to a` and `conjugacy for the second case`, and Theorem `Classification of algebras with nilpotent part E \ {E_{i,i+1}}` (`main.tex`, lines 277–285, 428–439).
- **Note**: For $1 \le i \le n - 2$, Section 3.2 asserts that $H_{pq} \in L_1$ conjugates to $H_{ab} \in L_2$ (with nilpotent part $E \setminus \{E_{i,i+1}\}$) iff $p = a$ (and for $q_r \le n - 2$, iff $(p, q) = (a, b)$), and for $i = n - 1$ claims that $\tau_{n-2,n-1}$ conjugates $H_{p,n-2}$ and $H_{p,n-1}$. In reality, for *every* $1 \le i \le n - 1$, the normalizer of $\mathrm{span}(E \setminus \{E_{i,i+1}\})$ is the minimal parabolic subgroup containing the transposition $\tau_{i,i+1}$ swapping indices $i$ and $i + 1$ (so at $i = n - 1$, the transposition is $\tau_{n-1,n}$, not $\tau_{n-2,n-1}$).
- **Counterexamples**:
  - `erratum_sec32_interior_swap` (`Errata.lean`): at $n = 5$, 0-indexed $i = 0$ (1-indexed $i = 1 \le n - 2 = 3$), the subalgebras with nilpotent part $E \setminus \{E_{1,2}\}$ and diagonal generators $H_{1,3}$ and $H_{2,3}$ (both with $q = 3 \le n - 2$) are $\mathrm{SL}(5, \mathbb C)$-conjugate via `signedPermSL (Equiv.swap 0 1)` despite $p = 1 \ne 2 = a$.
  - `erratum_sec32_last_index_off_by_one` (`Errata.lean`): at $n = 4$, 0-indexed $i = 2$ (1-indexed $i = n - 1 = 3$), the subalgebras with diagonal generators $H_{1,2}$ ($q = n - 2 = 2$) and $H_{1,3}$ ($b = n - 1 = 3$) are *not* conjugate, whereas those with $H_{1,3}$ and $H_{1,4}$ *are* conjugate.
- **Formalization**: `isSLConjugate_mkRegularDiag_nilpWithoutE_iff`, `isSLConjugate_mkStdRegular_nilpWithoutE_iff`, and `isSLConjugate_nilpWithoutE_span_hMat_singleton_iff` (`Normalizers.lean`). Notably, for subsets of the simple coroots $H = \{H_1, \dots, H_{n-1}\}$ (including the codimension-2 family $M_{ij}$), `isSLConjugate_mkStdRegular_nilpWithoutE_iff` confirms that conjugacy holds iff $i = j$ and the simple-coroot sets are identical.

---

### 5. Codimension-2 $M_{ij}$ Index Condition and Transposition Product

- **Source location**: `arXiv:2406.17833`, Section 4.2 Theorem `subalgebras of 2 dimension less` (`main.tex`, line 502) and Lemma `nilpotent classification 2 dimension less` (`main.tex`, lines 551, 568, 570, 588).
- **Note**:
  1. The display for $M_{ij}$ in Theorem `subalgebras of 2 dimension less` adds the condition "$i < j$", contradicting the stated count $(n - 1)(n - 1)$ and the proof on line 516 (which count all pairs $(i, j) \in \{1, \dots, n - 1\}^2$).
  2. The proof of Lemma `nilpotent classification 2 dimension less` writes $\tau_{(i+1,i+2)}\tau_{(i,i+1)} = \tau_{(i,i+2)}$, whereas the product of two overlapping adjacent transpositions is a $3$-cycle (transitivity of conjugacy still yields $\mathcal{N}_{C_i} \sim \mathcal{N}_{R_i}$). In addition, the stated class lists include an out-of-range singleton $\{\mathcal{N}_{n-1,n}\}$ / $\{N_{n-1,n}\}$.
- **Counterexamples**: `erratum_codimTwo_M_all_pairs` (`Errata.lean`: at $n = 3$, `(finsetM 3).card = 4` with `algM 0 0` and `algM 1 0` in `finsetM 3`) and `erratum_codimTwo_transposition_product` (`Errata.lean`: `Equiv.swap 1 2 * Equiv.swap 0 1 ≠ Equiv.swap 0 2` in `Equiv.Perm (Fin 3)`).
- **Formalization**: `CodimTwo.lean` (`finsetM`, `card_finsetM`, `card_finsetCodimTwo`) and `CodimTwoClass.lean` (`isSLConjugate_nilpNC_nilpNR`, `codimTwo_nilpotent_conjugacy_classification`, `codimTwo_conjugacy_classification`).

---

### 6. 2-Dimensional Subalgebras: $A_1$ Cardinality Formula and $B_1$ Nilpotent Dimension

- **Source location**: `arXiv:2406.17833`, Section 4.3 Theorem 1 (`main.tex`, line 595) and proof of Lemma `B_i are not conjugate` (`main.tex`, line 723).
- **Note**:
  1. Theorem 1 states that there are $\frac{n^4 - 2n^3 - n^2 + 2n}{8} = \binom{\binom{n}{2}}{2}$ subalgebras of type $A_1 = \mathrm{span}\{E_{ij}, E_{kl}\}$ ($i < j$, $k < l$, $\{i,j\} \cap \{k,l\} = \emptyset$). That formula counts all unordered pairs of distinct root vectors in $E$ (including overlapping pairs); the exact count of disjoint pairs is $3\binom{n}{4} = \frac{n(n-1)(n-2)(n-3)}{8}$.
  2. The proof of Lemma `B_i are not conjugate` claims that "$B_1$ has a different nilpotent dimension from $B_2, B_3$, and $B_4$". In fact, every subalgebra in $B_1, B_2, B_3, B_4$ has nilpotent dimension $1$; $B_1$ is instead separated from $B_2, B_3, B_4$ by its column/row action ranks $(3, 3)$ versus $(2, 3)$, $(2, 2)$, and $(3, 2)$ (and by being abelian).
- **Counterexamples**:
  - `erratum_dimTwo_card_A1` (`Errata.lean`): at $n = 4$, `(finsetA1 4).card = 3 ≠ 15 = (4^4 - 2·4^3 - 4^2 + 2·4)/8`.
  - `erratum_dimTwo_B1_nilpotentDim` (`Errata.lean`): at $n = 4$, explicit subalgebras in `classB1 4` and `classB3 4` both have `nilpotentDim = 1`.
- **Formalization**: `card_finsetA1` and `card_finsetA1_mul_eight` (`DimTwo.lean`), and the `(colRank, rowRank)` separation of $B_1, B_2, B_3, B_4$ in `DimTwoClass.lean`.

---

### 7. Codimension-$k$ Commutator Table (Cases 1 & 4) and $k > 2$ Conjugacy Statement

- **Source location**: `arXiv:2406.17833`, Section 4.4 commutator formulas and table (`main.tex`, lines 861, 875, 881) and Theorem `classification of d_i, r_j, and C_m` (`main.tex`, line 901).
- **Note**:
  1. In the commutator support formula for $[D_i, D_i]$ and Cases 1 and 4 of the codimension table, the omitted pairs end at $E_{i+k-1,i+k+1}$ and $E_{i+k-3,i+k}$ rather than $E_{i+k,i+k+2}$ and $E_{i+k-2,i+k+1}$, so the true codimensions of $[D_i, D_i]$ in $\mathcal{E}$ in Cases 1 and 4 are $2k - 1$ and $2k - 2$ (not $2k$ and $2k - 1$). In particular, the table's Case 1 formula $2k = k + 1 \implies k = 1$ would falsely forbid $\dim[D_i, D_i] = \dim[R_i, R_i]$ at $k = 2$, even though $D_i \sim R_i$ for $k = 2$. Across all six cases, the uniform dimension gap is $\dim[R_i, R_i] - \dim[D_i, D_i] = k - 2$ for $k \ge 2$.
  2. Theorem `classification of d_i, r_j, and C_m` states that "For $k > 2$, $D_i, R_j, C_m$ are not pairwise conjugate", directly contradicting the explicit $(k + 1)$-cycle conjugacy $C_i \sim R_i$ proved immediately above it (`main.tex`, lines 890–892). For $k \ge 3$, $R_i$ and $C_j$ are conjugate iff $i = j$, while $D_i$ is conjugate to neither $R_j$ nor $C_j$.
- **Counterexamples**:
  - `erratum_codimK_commutator_case1` (`Errata.lean`): at $n = 6, k = 2$, 0-indexed $i = 1$ (Case 1), the codimension of $[D_i, D_i]$ in $\mathcal{E}$ is $3 \ne 4 = 2k$, and $\dim[D_i, D_i] = \dim[R_i, R_i]$.
  - `erratum_codimK_commutator_case4` (`Errata.lean`): at $n = 5, k = 2$, 0-indexed $i = 0$ (Case 4), the codimension of $[D_i, D_i]$ in $\mathcal{E}$ is $2 \ne 3 = 2k - 1$.
  - `erratum_codimK_gt_two_row_col_conjugate` (`Errata.lean`): at $n = 4, k = 3$, 0-indexed $i = 0$, `IsSLConjugate (rowAlgK 4 3 i) (colAlgK 4 3 i)`.
- **Formalization**: `not_mem_supportMul_diagPairsK_iff`, `card_sdiff_supportMul_diagPairsK`, `finrank_commutatorSub_rowAlgK_eq_add`, and `codimK_classification_gt_two` (`CodimK.lean`).

---

### 8. Section 3.1 Full-Nilpotent $H_{pq}$ Conjugacy Criterion (`⇐` Direction)

- **Source location**: `arXiv:2406.17833`, Section 3.1 Lemma `conjugacy of H for full nilpotent basis` (`main.tex`, lines 261–264).
- **Note**: The lemma states that $H_{pq} \in L_1 = \mathrm{span}(E \cup \{H_{p_1,q_1}, \dots, H_{p_k,q_k}\})$ conjugates to $H_{ab} \in L_2 = \mathrm{span}(E \cup \{H_{a_1,b_1}, \dots, H_{a_k,b_k}\})$ *if and only if* $p = a$. The row-action argument preceding the lemma proves only the necessity ($p = a$), while the sufficiency fails whenever $p = a$ and $q \ne b$ (as the paper itself uses on the very next line when distinguishing $H_k$ from $H_{k,q}$).
- **Counterexample**: `erratum_sec31_full_hMat_same_first_index` (`Errata.lean`): at $n = 3$, $\mathrm{span}(E \cup \{H_{0,1}\})$ and $\mathrm{span}(E \cup \{H_{0,2}\})$ share $p = a = 0$ yet are not $\mathrm{SL}(3, \mathbb C)$-conjugate.
- **Formalization**: `isSLConjugate_full_span_hMat_singleton_iff` and `isSLConjugate_mkRegularDiag_full_iff` (`Normalizers.lean`).

---

### 9. Section 4.2 Coordinate-Subspace Equalities for $\mathcal{N}_{R_i}$ and $\mathcal{N}_{C_i}$

- **Source location**: `arXiv:2406.17833`, Section 4.2 Lemmas `R_i conjugation` and `C_i conjugation` (`main.tex`, lines 534–549).
- **Note**: In addition to the derived-vs.-lower-central-series issue (Note 2) and copy-paste occurrences of $\mathcal{N}_{i,j}$ in Lemma `C_i conjugation`, the statements assert exact coordinate-subspace equalities $\mathcal{N}_{R_i}^{n-(i+1)} v = \mathbb C^n_i$ and $v^T \mathcal{N}_{C_i}^i = [0_1 \dots 0_{i+1}\; \ast \dots \ast]$. Because $\mathcal{N}_{R_i}$ and $\mathcal{N}_{C_i}$ are obtained from $\mathcal{N}_{i,i+1}$ by adjacent transpositions $\tau_{i,i+1}$ and $\tau_{i+1,i+2}$, their iterated lower-central-series action spaces are coordinate-permuted subspaces of the *same dimension* ($i$ and $n - (i + 1)$, respectively), rather than the standard initial/final coordinate subspaces $\mathbb C^n_i$ and $\mathrm{rowCoordSubspace}\, n\, (i + 1)$.
- **Counterexamples**:
  - `erratum_codimTwo_nilpNR_subspace_ne` (`Errata.lean`): at $n = 4$, 0-indexed $i = 0$, `leftActionSpace (lcsTerm (nilpNR i) 1) ≠ coordSubspace 4 1` (it contains $e_1$ rather than $e_0$).
  - `erratum_codimTwo_nilpNC_subspace_ne` (`Errata.lean`): at $n = 4$, 0-indexed $i = 0$, `rightActionSpace (lcsTerm (nilpNC i) 0) ≠ rowCoordSubspace 4 2` (it contains $e_1$).
- **Formalization**: `colRank_lcsTerm_nilpNR` and `rowRank_lcsTerm_nilpNC` (`CodimTwoClass.lean`), which prove the exact conjugation-invariant column and row ranks.

---

### 10. Lemma `action of c_m on row vectors` Typographical Indices

- **Source location**: `arXiv:2406.17833`, Section 4.4 Lemma `action of c_m on row vectors` (`main.tex`, lines 846–849).
- **Note**: The statement prints "$p < n$" and "$(\mathbb C^n)(C_m)^p$" twice, rather than comparing $C_p$ and $C_m$ for $p < m$ (matching the $D_i$ and $R_j$ row-action lemmas and the $C_m$ column-action lemma).
- **Formalization**: `rowRank_lcsTerm_colAlgK_low` and `rowRank_lcsTerm_colAlgK_high` (`CodimK.lean`) formalize the intended $p < m$ comparison between $C_p$ and $C_m$.

---

### 11. Section 4.3 Definition of $A_1, \dots, C_2$ Index Bounds

- **Source location**: `arXiv:2406.17833`, Section 4.3 Definition 1 (`main.tex`, lines 616–628).
- **Note**: In the formal definition of the nine 2-dimensional families $A_1, \dots, C_2$, the upper bounds for matrix indices are written as $n - 1$ instead of $n$, $A_1$ prints $2 \le$ instead of $1 \le$, and $C_1$ omits the non-adjacency condition $l \neq k + 1$ stated in the preceding enumeration theorem.
- **Formalization**: `classA1`–`classC2` (`DimTwo.lean`) use the exact upper-triangular index ranges (`Fin n` for matrix entries and `Fin (n - 1)` for simple coroots, with `k.val + 1 < l.val` for `classC1`) matching the enumeration theorem.

---

### 12. Section 4.3 Implicit $n \ge 4$ Hypothesis for 9 Conjugacy Classes

- **Source location**: `arXiv:2406.17833`, Section 4.3 Theorem `Classification of 2D subalgebras of sl(n, C)` (`main.tex`, lines 770–772).
- **Note**: The theorem states that there are 9 conjugacy classes ($A_1, A_2, A_3, B_1, B_2, B_3, B_4, C_1, C_2$) without an explicit lower bound on $n$. For $n < 4$, some of these families are empty (in particular, $A_1$ requires 4 distinct indices in $\{1, \dots, n\}$ and $C_1$ requires non-adjacent simple coroots $H_k, H_l$ with $k + 1 < l$).
- **Formalization**: `card_dimTwo_conjugacyClasses` and `dimTwo_complete_classification` (`DimTwoClass.lean`) make the nonemptiness hypothesis `4 ≤ n` explicit.

## Source & Attribution

- **Title**: *Classification of Certain Regular Subalgebras of $\mathfrak{sl}(n, \mathbb C)$ up to Conjugacy*
- **Author(s)**: Shreya Dhar
- **Copyright**: Copyright © 2024 Shreya Dhar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.17833 (`arXiv:2406.17833v1`); arXiv math.RT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
