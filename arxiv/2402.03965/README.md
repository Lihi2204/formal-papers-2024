# Cyclic and BCH Codes whose Minimum Distance Equals their Maximum BCH Bound

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization (under standard Lean axioms) of the preprint
*Cyclic and BCH Codes whose Minimum Distance Equals their Maximum BCH bound* (`arXiv:2402.03965v1`)
by José Joaquín Bernal, Diana H. Bueno-Carreño, and Juan Jacobo Simón.

## Formalization Notes

The notes below record statement discrepancies and explicit boundary conventions identified while
formalizing José Joaquín Bernal, Diana H. Bueno-Carreño, and Juan Jacobo Simón, *"Cyclic and BCH
Codes whose Minimum Distance Equals their Maximum BCH bound"* (`arXiv:2402.03965v1`, `main.tex`).

### Theorem 26 (Section 4, lines 618–620) — Narrow-Sense Condition $b = 1$

#### Compiled source statement

In Section 2 (line 161), the paper defines a BCH code of designed distance $\delta$ with
respect to $\alpha \in U_n$ in the broad sense:

> *"A cyclic code $C$ in $\mathbb{F}_q(n)$, with generator polynomial $g(x)$, is a BCH code of
> designed distance $\delta$ if there exists $\alpha \in U_n$ and $b \in \{0, \dots, n-1\}$ such
> that $g(x)$ is the polynomial with the lowest degree over $\mathbb{F}_q$ such that
> $\{\alpha^{b+j} \mid j = 0, \dots, \delta - 2\} \subseteq Z(C)$. We denote such a code by
> $B_q(\alpha, \delta, b)$."*

In Section 4 (lines 618–620), Theorem 26 states:

> **Theorem 26 ([6]).** *"Let $h, m \in \mathbb{N}$. A BCH code $C$ of length $n = q^m - 1$ and
> designed distance $\delta = q^h - 1$ over $\mathbb{F}_q$ satisfies that $d(C) = \Delta(C)$."*

#### Comparison with the cited reference and broad-sense counterexample

The cited reference [6] (F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting
Codes*, North-Holland, 1977, Chapter 9, §2, Theorem 5, p. 261) states this theorem specifically for
**narrow-sense** primitive BCH codes ($b = 1$, with $h \le m$), where the existence of an
$\mathbb{F}_q$-linear subspace $V \subseteq \mathbb{F}_{q^m}$ of cardinality $q^h$ yields a nonzero
codeword supported on $V \setminus \{0\}$ of weight $q^h - 1 = \delta$ vanishing at
$\alpha^1, \alpha^2, \dots, \alpha^{q^h - 2}$ (for $1 \le h \le m$, and $C = \top$ with
$d(C) = \Delta(C) = 1$ when $h = 0$).

For general starting exponents $b \in \mathbb{Z}_n$ (broad-sense BCH codes $B_q(\alpha, \delta, b)$
under the paper's Section 2 definition), the conclusion $d(C) = \Delta(C)$ does not hold in
general:

* Let $q = 2$, $m = 4$ ($n = 2^4 - 1 = 15$), $h = 2$ ($\delta = 2^2 - 1 = 3$), and
  $b = 5 \in \mathbb{Z}_{15}$.
* For any primitive $15$-th root of unity $\alpha \in \mathbb{F}_{16}$, the broad-sense BCH code
  $C = B_2(\alpha, 3, 5)$ has defining set
  $$D_\alpha(C) = C_2(5) \cup C_2(6) = \{5, 10\} \cup \{3, 6, 9, 12\} = \{3, 5, 6, 9, 10, 12\}.$$
* Because $D_\alpha(C)$ is invariant under multiplication by every unit $u \in \mathbb{Z}_{15}^\times$
  and its longest run of consecutive elements has length $2$ ($\{5, 6\}$ and $\{9, 10\}$), its
  maximum BCH bound across all primitive $15$-th roots of unity is
  $$\Delta(C) = \max_{\beta \in U_{15}} \mathrm{BCH}(D_\beta(C)) = 3.$$
* On the other hand, the minimum Hamming distance of $C$ is $d(C) = 4 \neq 3$: $C$ contains the
  weight-$4$ codeword with polynomial
  $1 + X^3 + X^5 + X^8 = (1 + X^2)(1 + X + X^2)(1 + X + X^2 + X^3 + X^4)$, while no codeword in $C$
  has weight $3$ because every codeword $c \in C$ vanishes at the four primitive $5$-th roots of
  unity $\alpha^3, \alpha^6, \alpha^9, \alpha^{12}$, forcing each of the five residue classes modulo
  $5$ to sum to $\sum_{i=0}^{14} c_i$ in $\mathbb{F}_2$ (so any odd-weight codeword has weight at
  least $5$).

#### Formalization in `Papers/arxiv_2402_03965/BCHApplications.lean`

* **Amended narrow-sense theorem ($b = 1$)**:
  `Papers.arxiv_2402_03965.hammingMinDist_eq_maxBCHBound_narrowSense_bchCode_pow_sub_one` proves
  that for any narrow-sense BCH code $C = B_q(\alpha, \delta, 1)$ of length $n = |\mathbb{L}| - 1$
  with designed distance $1 \le \delta = |V| - 1 \le n$ associated to a finite additive subgroup
  $V \subseteq \mathbb{L}$, $d(C) = \Delta(C) = \delta$. Its companion
  `Papers.arxiv_2402_03965.hammingMinDist_eq_maxBCHBound_narrowSense_bchCode_field_pow_sub_one`
  constructs an $\mathbb{F}_q$-subspace $V \subseteq \mathbb{L}$ of dimension $h$ ($1 \le h \le m$,
  cardinality $q^h$) and handles $h = 0$ separately ($C = \top$, $d(C) = \Delta(C) = 1$).
* **Broad-sense counterexample ($b = 5, n = 15, \delta = 3$)**:
  `Papers.arxiv_2402_03965.bchCode_fifteen_three_five_maxBCHBound_ne_hammingMinDist` proves that
  for $C = B_2(\alpha, 3, 5)$,
  $$\Delta(C) = 3, \qquad d(C) = 4, \qquad d(C) \neq \Delta(C).$$

### Example 29 (Section 4, line 650) — Dimension and Generator of $B_2(\alpha, 5, 11)$

In Section 4 (line 650), the paper writes that *"the code
$\left(\varphi_{\alpha,\overline{h_1 h_2 h_3 h_5}}^{-1}\right)$, where $h_1, h_2, h_3, h_5$ were
defined in Example 22, is the code $B_2(\alpha, 5, 11)$ of dimension $10$."* In $\mathbb{F}_2(15)$,
$h_1 h_2 h_3 h_5 = X^{11} + X^{10} + X^9 + X^8 + X^6 + X^4 + X^3 + 1$ has support $\{0, 3, 4, 6, 8,
9, 10, 11\}$, which is not a union of $2$-cyclotomic cosets modulo $15$ (e.g. $2 \cdot 3 = 6$ is
present while $2 \cdot 6 = 12$ is absent), so $\varphi^{-1}_{\alpha, h_1 h_2 h_3 h_5} \notin
\mathbb{F}_2[X]$. Meanwhile, $B_2(\alpha, 5, 11)$ coincides with $(\varphi^{-1}_{\alpha, h_2 h_3
h_5})$ from Example 22, which has defining set $D_\alpha = C_2(3) \cup C_2(7)$ of cardinality $8$,
dimension $15 - 8 = 7$ (rather than $10$), and $d = \Delta = 5$ (verified in
`Papers.arxiv_2402_03965.example_twenty_nine_n15`).

### Example 30 (Section 4, line 656) — Identification of $(\varphi^{-1}_{\alpha, h_1 h_3 h_5 h_6})$

In Section 4 (line 656), the paper writes that *"$\left(\varphi_{\alpha,\overline{h_1 h_3 h_5
h_6}}^{-1}\right)$ is the BCH code $B_2(\alpha, 10, 17)$ of dimension $10$."* In $\mathbb{F}_2(21)$,
$C'_{23} = (\varphi^{-1}_{\alpha, h_1 h_3 h_5 h_6})$ from Example 23 has defining set
$D_\alpha(C'_{23}) = C_2(5) \cup C_2(7) \cup C_2(9)$ of cardinality $11$, dimension $21 - 11 = 10$,
and $d(C'_{23}) = \Delta(C'_{23}) = 5$; this code is $B_2(\alpha, 4, 13)$. By contrast,
$B_2(\alpha, 10, 17)$ has defining set of cardinality $19$ and dimension $2$. Applying Theorem 24
to $f' = h_1 h_3 h_5 h_6$ ($\deg f' = 16$, $k = 0$) produces the dimensional-extended code
$B_2(\alpha, 5, 17)$ of dimension $12$ with $C'_{23} \le B_2(\alpha, 5, 17)$ and $d = \Delta = 5$
(verified in `Papers.arxiv_2402_03965.example_thirty_n21`).

### Explicit Nonzero and Non-Degeneracy Hypotheses

In the Lean formalization, the following standard nonzero/non-degeneracy assumptions implicit in
the prose are stated explicitly:

* **Proposition 13**: `hf0 : f ≠ 0` (`polyApparentDist_eq_sub_natDegree_mPoly_iff_exists_dvd`
  and `polyApparentDist_eq_sub_natDegree_mPoly_iff_exists_associated`), since `f = 0` has
  $d^*(0) = 0 = n - \deg(m_0)$ while $0 \nmid X^n - 1$.
* **Theorem 14 and Corollaries 15–16**: `hC : cyclicCodeOfGenPoly n g ≠ ⊥`, excluding the trivial
  zero code.
* **Corollary 21**: `hm : 2 ≤ m` (`orderOf_two_zmod_eq_of_eq_two_pow_sub_one` and
  `exists_finset_binaryCyclicCode_hammingMinDist_eq_maxBCHBound`), excluding $m = 0$ ($n = 0$) and
  the trivial length-$1$ case $m = 1$.

## Source & Attribution

* **Title**: *Cyclic and BCH Codes whose Minimum Distance Equals their Maximum BCH bound*
* **Author(s)**: José Joaquín Bernal, Diana H. Bueno-Carreño, and Juan Jacobo Simón
  (Departamento de Matemáticas, Universidad de Murcia, 30100 Murcia, Spain; and Pontificia
  Universidad Javeriana, Cali, Colombia)
* **Copyright**: Copyright © 2024 José Joaquín Bernal, Diana H. Bueno-Carreño, and Juan Jacobo
  Simón (retained under CC BY 4.0)
* **Source**: <https://arxiv.org/abs/2402.03965>, version `arXiv:2402.03965v1` (submitted
  2024-02-06)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (full legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
* **Disclaimer of Warranties**: Pursuant to Section 5 of the Creative Commons Attribution 4.0
  International Public License (<https://creativecommons.org/licenses/by/4.0/legalcode>), the
  original work is provided "as-is" and "as-available", without representations or warranties of
  any kind.
* **Modifications / Adaptation Notice**: The Lean 4 modules
  (`Papers/arxiv_2402_03965/Preliminaries.lean`,
  `Papers/arxiv_2402_03965/ApparentDistance.lean`,
  `Papers/arxiv_2402_03965/MinDistanceBCH.lean`,
  `Papers/arxiv_2402_03965/BinPolyHelpers.lean`,
  `Papers/arxiv_2402_03965/CyclicConstructions.lean`,
  `Papers/arxiv_2402_03965/BCHApplications.lean`, and
  `Papers/arxiv_2402_03965/BCHExamples.lean`) and accompanying documentation (`README.md` and
  `## Formalization Notes`) constitute an AI-generated Lean 4 formalization adapted from
  `arXiv:2402.03965v1`, translating the paper's definitions, theorems, proofs, and concrete
  examples into machine-checked Lean 4 code. No endorsement by, or affiliation with, the original
  authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, theorems, corollaries, and concrete examples from Sections
2, 3, and 4 of `arXiv:2402.03965v1` are formalized inside `namespace Papers.arxiv_2402_03965`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s:

1. **Section 2 (Part I) — Preliminaries (`Papers/arxiv_2402_03965/Preliminaries.lean`)**:
   * Canonical polynomial reduction $\overline{f} = f \bmod (X^n - 1)$
     (`Papers.arxiv_2402_03965.polyModXn`), cyclic support in $\mathbb{Z}_n$
     (`Papers.arxiv_2402_03965.polySupportZMod`), and polynomial weight
     (`Papers.arxiv_2402_03965.polyWeight`).
   * Defining sets of polynomials and codes (`Papers.arxiv_2402_03965.polyDefiningSet`,
     `Papers.arxiv_2402_03965.codeDefiningSet`), $q$-cyclotomic cosets modulo $n$
     (`Papers.arxiv_2402_03965.cyclotomicCoset`,
     `Papers.arxiv_2402_03965.IsUnionOfCyclotomicCosets`), coset cardinality, and root-change
     scaling (Remark 1).
   * Discrete Fourier transform (Mattson–Solomon polynomial) $\varphi_{\alpha, f}$ and its inverse
     $\varphi^{-1}_{\alpha, g}$, Hadamard product $\star$, Fourier inversion, support/defining-set
     duality, and base-field descent criteria (Remark 3 and Lemma 4).
2. **Section 2 (Part II) — Apparent Distance (`Papers/arxiv_2402_03965/ApparentDistance.lean`)**:
   * Apparent distance $d^*(g)$ of a polynomial (`Papers.arxiv_2402_03965.polyApparentDist`,
     `Papers.arxiv_2402_03965.supportApparentDist`, Definition 5, Example 6, Equations (2)–(3)),
     apparent distance $d^*_\alpha(C)$ and $d^*(C)$ of a cyclic code, optimal and reduced root sets
     $\mathcal{R}(C)$ and $\mathcal{R}_\alpha$ (`Papers.arxiv_2402_03965.optimalRoots`,
     `Papers.arxiv_2402_03965.coprimeCosetReps`, `Papers.arxiv_2402_03965.reducedRoots`),
     consecutive-run BCH bound $\mathrm{BCH}(D_\alpha(C))$, Bose distance
     (`Papers.arxiv_2402_03965.boseDistance`, maximizing over all primitive $n$-th roots of unity
     $\alpha' \in U_n$ and starting exponents $b' \in \mathbb{Z}_n$), and maximum BCH bound
     $\Delta(C)$ (`Papers.arxiv_2402_03965.definingSetBCHBound`,
     `Papers.arxiv_2402_03965.maxBCHBound`), Camion's equality $\Delta(C) = d^*(C)$
     (`Papers.arxiv_2402_03965.maxBCHBound_eq_codeApparentDist`), the BCH lower bound
     $d^*(C) \le d(C)$ (`Papers.arxiv_2402_03965.codeApparentDist_le_hammingMinDist`),
     Corollary 9, and Examples 1, 2, 8, and 10.
3. **Section 3 (Part I) — Minimum Distance and BCH Bound
   (`Papers/arxiv_2402_03965/MinDistanceBCH.lean`)**:
   * Shift-invariant monic gcd $m_g = \gcd(X^h g, X^n - 1)$ (`Papers.arxiv_2402_03965.mPoly`,
     Equation (6)), Lemma 11 ($d^*(g) \le n - \deg(m_g)$, with equality $d^*(g) = n - \deg(g)$ when
     $g \mid X^n - 1$), Lemma 12 ($n - \deg(m_{\varphi_{\alpha, c}}) = \omega(c)$), and Proposition
     13 ($d^*(f) = n - \deg(m_f) \iff \exists h < n,\, \overline{X^h f} \mid X^n - 1$).
   * Necessary and sufficient conditions for a nonzero cyclic code $C$ to satisfy $d(C) = \Delta(C)$
     in terms of Fourier transforms and divisors of $X^n - 1$ (Theorem 14, Corollary 15, Corollary
     16, and Corollary 17), plus Corollary 18 constructing permutation-equivalent cyclic codes
     $C_\alpha = (\varphi^{-1}_{\alpha, \overline{X^k g}})$ with $\Delta(C_\alpha) = d(C_\alpha)$
     and $\dim_{\mathbb{F}_q}(C_\alpha) = |\mathrm{supp}(g)|$.
4. **Section 3 (Part II) — Cyclic Code Constructions
   (`Papers/arxiv_2402_03965/CyclicConstructions.lean` and `BinPolyHelpers.lean`)**:
   * Sufficient number-theoretic divisor condition for constructing $q$-ary cyclic codes with
     $d(C) = \Delta(C)$ (Corollary 20), lower bound $\ge \phi(n)/m$ on binary cyclic codes of
     length $n = 2^m - 1$ with $d(C) = \Delta(C) = m$ (Corollary 21), and concrete code
     constructions and parameter tables for $n = 45$, $n = 15$, and $n = 21$ (Examples 19, 22, and
     23).
5. **Section 4 — Applications to BCH Codes (`Papers/arxiv_2402_03965/BCHApplications.lean` and
   `BCHExamples.lean`)**:
   * BCH codes $B_q(\alpha, \delta, b)$ (`Papers.arxiv_2402_03965.bchCode`), code-level Bose distance
     (`Papers.arxiv_2402_03965.codeBoseDistance`, `codeBoseDistance_le_maxBCHBound`,
     `example_two_n21_code_bose_lt_bch`), their defining sets, dimension, and permutation equivalence
     across primitive $n$-th roots of unity.
   * Theorem 24 (`Papers.arxiv_2402_03965.bchCode_hammingMinDist_eq_maxBCHBound_of_idftPoly_mem_range`)
     and Corollary 28
     (`Papers.arxiv_2402_03965.exists_bchCode_hammingMinDist_eq_maxBCHBound_of_gcd_dvd`),
     constructing BCH codes $C_\alpha = B_q(\alpha, \delta, b)$ with $\delta = \Delta(C_\alpha) =
     d(C_\alpha)$.
   * Theorem 26: repaired narrow-sense classical theorem ($b = 1$,
     `Papers.arxiv_2402_03965.hammingMinDist_eq_maxBCHBound_narrowSense_bchCode_pow_sub_one` and
     `Papers.arxiv_2402_03965.hammingMinDist_eq_maxBCHBound_narrowSense_bchCode_field_pow_sub_one`)
     and a formal broad-sense counterexample for $b \neq 1$
     (`Papers.arxiv_2402_03965.bchCode_fifteen_three_five_maxBCHBound_ne_hammingMinDist`; see
     `## Formalization Notes`).
   * Concrete dimensional-extension and BCH code examples for $n = 45$, $n = 15$, $n = 21$, and
     $n = 33$ (`BCHExamples.lean`: Examples 25, 27, 29, 30, and 31).

## Correspondence Table

| Source item (`arXiv:2402.03965v1`) | Lean module | Main declaration(s) |
|:--- |:--- |:--- |
| Section 2, Remark 1 | `Preliminaries.lean`, `ApparentDistance.lean` | `codeDefiningSet_of_pow_eq`, `codeDefiningSet_of_pow_mul_q_pow_eq`, `example_remark_one_n41` |
| Section 2, Example 2 | `ApparentDistance.lean`, `BCHApplications.lean` | `boseDistance`, `example_two_n21_bose_lt_bch`, `codeBoseDistance`, `example_two_n21_code_bose_lt_bch` |
| Section 2, Remark 3 | `Preliminaries.lean` | `idftPoly_dftPoly`, `dftPoly_idftPoly`, `polyWeight_eq_sub_card_polyDefiningSet_dftPoly`, `mem_range_map_idftPoly_iff_pow_eq`, `mem_range_map_idftPoly_iff_of_isPrimitiveRoot`, `isUnionOfCyclotomicCosets_polySupportZMod_of_idftPoly_mem_range` |
| Section 2, Lemma 4 | `Preliminaries.lean` | `idftPoly_mem_range_of_hadamardMul_self_of_isUnionOfCyclotomicCosets` |
| Section 2, Definition 5 | `ApparentDistance.lean` | `polyApparentDist`, `supportApparentDist`, `polyApparentDist_eq_supportApparentDist` |
| Section 2, Example 6 (lines 208–213) | `ApparentDistance.lean` | `polyApparentDist_example_six` |
| Section 2, Equations (2)–(3) | `ApparentDistance.lean` | `polyApparentDist_le_sub_card_polyDefiningSet`, `polyApparentDist_dftPoly_le_polyWeight` |
| Section 2, Definition 7 & Equations (4)–(5) | `ApparentDistance.lean` | `maxBCHBound_eq_codeApparentDist`, `codeApparentDist_le_hammingMinDist` |
| Section 2, Example 8 (lines 250–252) | `ApparentDistance.lean` | `example_eight_n17` |
| Section 2, Corollary 9 | `ApparentDistance.lean` | `hammingMinDist_eq_maxBCHBound_of_polyApparentDist_dftPoly_eq_polyWeight` |
| Section 2, Example 10 | `ApparentDistance.lean` | `example_ten_n21` |
| Section 3, Equations (6)–(7) | `MinDistanceBCH.lean` | `mPoly`, `mPoly_X_pow_mul`, `mPoly_polyModXn_X_pow_mul` |
| Section 3, Lemma 11 | `MinDistanceBCH.lean` | `polyApparentDist_le_sub_natDegree_mPoly`, `polyApparentDist_eq_sub_natDegree_of_dvd_X_pow_sub_one` |
| Section 3, Lemma 12 | `MinDistanceBCH.lean` | `sub_natDegree_mPoly_dftPoly_eq_polyWeight`, `sub_natDegree_mPoly_dftPoly_codewordToPoly_eq_hammingNorm` |
| Section 3, Proposition 13 | `MinDistanceBCH.lean` | `polyApparentDist_eq_sub_natDegree_mPoly_iff_exists_dvd`, `polyApparentDist_eq_sub_natDegree_mPoly_iff_exists_associated` |
| Section 3, Theorem 14 | `MinDistanceBCH.lean` | `hammingMinDist_eq_maxBCHBound_iff_exists_poly`, `exists_dvd_of_hammingMinDist_eq_maxBCHBound` |
| Section 3, Corollary 15 | `MinDistanceBCH.lean` | `hammingMinDist_eq_maxBCHBound_iff_exists_divisor` |
| Section 3, Corollary 16 | `MinDistanceBCH.lean` | `hammingMinDist_eq_maxBCHBound_iff_exists_divisor_definingSet` |
| Section 3, Corollary 17 (lines 487–493) | `MinDistanceBCH.lean` | `hammingMinDist_eq_maxBCHBound_of_polyModXn_X_pow_mul_dftPoly_idempotent_dvd` |
| Section 3, Corollary 18 | `MinDistanceBCH.lean` | `fourierCyclicCode_hammingMinDist_eq_maxBCHBound`, `fourierCyclicCode_finrank_eq_polyWeight`, `fourierCyclicCode_isPermutationEquivalent` |
| Section 3, Example 19 | `CyclicConstructions.lean` | `example_nineteen_n45` |
| Section 3, Corollary 20 | `CyclicConstructions.lean` | `exists_code_hammingMinDist_eq_maxBCHBound_of_gcd_dvd` |
| Section 3, Corollary 21 | `CyclicConstructions.lean` | `card_coprimeCosetReps_mul_orderOf_eq_totient`, `orderOf_two_zmod_eq_of_eq_two_pow_sub_one`, `exists_finset_binaryCyclicCode_hammingMinDist_eq_maxBCHBound` |
| Section 3, Example 22 | `CyclicConstructions.lean` | `example_twenty_two_n15` |
| Section 3, Example 23 | `CyclicConstructions.lean` | `example_twenty_three_n21` |
| Section 4, Theorem 24 | `BCHApplications.lean` | `bchCode_hammingMinDist_eq_maxBCHBound_of_idftPoly_mem_range` |
| Section 4, Example 25 | `BCHExamples.lean` | `example_twenty_five_n45` |
| Section 4, Theorem 26 | `BCHApplications.lean` | `hammingMinDist_eq_maxBCHBound_narrowSense_bchCode_pow_sub_one`, `hammingMinDist_eq_maxBCHBound_narrowSense_bchCode_field_pow_sub_one`, `bchCode_fifteen_three_five_maxBCHBound_ne_hammingMinDist` |
| Section 4, Example 27 (lines 624–632) | `BCHExamples.lean` | `example_twenty_seven_n15` |
| Section 4, Corollary 28 | `BCHApplications.lean` | `exists_bchCode_hammingMinDist_eq_maxBCHBound_of_gcd_dvd` |
| Section 4, Example 29 (lines 645–651) | `BCHExamples.lean` | `example_twenty_nine_n15` |
| Section 4, Example 30 (lines 653–657) | `BCHExamples.lean` | `example_thirty_n21` |
| Section 4, Example 31 (lines 662–664) | `BCHExamples.lean` | `example_thirty_one_n33` |
