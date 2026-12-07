# Formalization of `arXiv:2405.08112v1`: Affine Permutation Groups of Decreasing Cartesian Codes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records the five local statement discrepancies identified while formalizing
Eduardo Camps-Moreno, Hiram H. López, Eliseo Sarmiento, and Ivan Soprunov, *"On the affine
permutation group of certain decreasing Cartesian codes"* (`arXiv:2405.08112v1`,
`ISIT.tex`). Each item below is a locally repairable discrepancy:
every counterexample theorem in `Papers/arxiv_2405_08112/Errata.lean` satisfies all standing
Section II assumptions ($|A_i| \ge 2$, reduced exponent sets $L \subseteq \Delta$, divisibility
closure, and Borel closure where stated) and compiles strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), and all amended statements and downstream
results are proved in full in `MultiplicativeSubgroups.lean` and `AdditiveSubgroups.lean`.

---

### 1. Missing Subgroup Cardinality Condition in Lemma 14 (`ISIT.tex:318-324`)

- **Compiled source statement (`ISIT.tex:318-324`)**: For $\mathcal{A} = \prod_{k=1}^m G_k$ with
  every $G_k$ a nontrivial subgroup of $\mathbb{F}_q^\ast$, any $1 \le i \le m$, any
  $a \in \mathbb{F}_q^m$ of weight at least $2$, and any $b \in \mathbb{F}_q$, there exists
  $g \in \mathcal{A}$ such that $a \cdot g + b \notin G_i$.
- **Note**: In the proof (`ISIT.tex:334`), an affine image $a_1 G_1 + d$ of size $|G_1|$
  can still be a proper subset of $G_i$ when $|G_1| < |G_i|$ (it only contradicts
  $|a_1 G_1 + d| = |G_i|$ when $|G_i| \le |G_1|$). Note that Proposition 15
  (`ISIT.tex:348-352`) remains true as stated via induction on subgroup
  cardinality, which always guarantees a nonzero entry $a_j$ in a coordinate with
  $|G_i| \le |G_j|$.
- **Counterexample (`Papers.arxiv_2405_08112.erratum1_lemma14_witness`,
  `Papers.arxiv_2405_08112.erratum1_lemma14_counterexample`)**: Over $\mathbb{F}_5$ with
  $m = 3$, $G_0 = G_1 = \{1, 4\} \le \mathbb{F}_5^\ast$ ($|G_0| = |G_1| = 2 > 1$),
  $G_2 = \mathbb{F}_5^\ast$ ($|G_2| = 4 > 1$), $a = (1, 2, 0)$ (weight $2$), and $b = 0$, every
  $g \in G_0 \times G_1 \times G_2$ satisfies $a \cdot g + b = g_0 + 2 g_1 \in \{1, 2, 3, 4\} = G_2$.
- **Formalization**: Requiring $\exists j,\; a_j \ne 0 \land |G_i| \le |G_j|$ restores the escape
  property (`Papers.arxiv_2405_08112.lemma12_repaired_dot_not_mem` in
  `MultiplicativeSubgroups.lean`).

---

### 2. Omitted Nonsingularity and Lower Triangularity in Corollary 18 (`ISIT.tex:388-396`) and Theorem 20 (`ISIT.tex:428-437`)

- **Compiled source statements**:
  - Corollary 18 (`ISIT.tex:388-396`) states that for a decreasing Borel
    code $L(\mathbb{F}_q^s \times (\mathbb{F}_q^\ast)^{m-s})$, $T(x) = Ax + b$ belongs to
    $\mathrm{Perm}_A(L(\mathcal{A}))$ whenever $A = \mathrm{diag}(A_1, I_{m-s})$ with $A_1$
    lower triangular and $b_i = 0$ for $i > s$, omitting invertibility of $A_1$.
  - Theorem 20 (`ISIT.tex:428-437`) states the block-subgroup analogue for
    $\mathcal{A} = \mathbb{F}_q^{m_0} \times \prod_{i=1}^l G_i^{m_i}$ with
    $A = \mathrm{diag}(A_0, I_{m_1}, \ldots, I_{m_l})$ and $b_i = 0$ for $i > m_0$, omitting
    both invertibility and lower triangularity of $A_0$ (even though the proof at `ISIT.tex:440`
    explicitly invokes lower triangularity).
- **Counterexamples**:
  - **Singular block**: Over $\mathbb{F}_3$ with $s = m_0 = 1$, one torus coordinate
    ($|\mathbb{F}_3^\ast| = 2 \ge 2$), $L = \{1, x_0\} \subseteq \Delta$ (divisibility- and
    Borel-closed), $b = 0$, and $A_1 = (0)$ (lower triangular), $T(\mathcal{A}) \neq \mathcal{A}$
    so $T$ is not an affine permutation
    (`Papers.arxiv_2405_08112.erratum2_cor18_singular_counterexample`,
    `Papers.arxiv_2405_08112.erratum2_theorem20_singular_counterexample`).
  - **Invertible non-lower-triangular block**: Over $\mathbb{F}_3$ with $m_0 = 2$, $l = 1$,
    $m_1 = 1$, $G_0 = \mathbb{F}_3^\ast$, $L = \{1, x_0\}$ (divisibility- and Borel-closed),
    $b = 0$, and $A_0 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ ($\det A_0 = -1 \ne 0$),
    $T$ fixes $\mathcal{A}$ yet maps $x_0 \mapsto x_1 \notin \mathrm{Span}_{\mathbb{F}_3}(L)$
    (`Papers.arxiv_2405_08112.erratum2_theorem20_non_lower_triangular_counterexample`).
- **Formalization**: Requiring both `Matrix.IsLowerTriangular` and `IsUnit det` on $A_1$ (resp. $A_0$)
  yields the exact sufficient conditions
  `Papers.arxiv_2405_08112.cor16_repaired_mixedTorus_isAffinePermutation` and
  `Papers.arxiv_2405_08112.theorem18_repaired_blockTorus_isAffinePermutation`.

---

### 3. Omitted Nonzero Scalar Condition $a \neq 0$ in Example 22 (`ISIT.tex:519-521`)

- **Compiled source statement (`ISIT.tex:519-521`)**: In $\mathbb{F}_{16}$ with
  $G = \alpha^6 \mathbb{F}_2 + \alpha^{11} \mathbb{F}_2 = \alpha \mathbb{F}_4$, the final
  equivalence states that $T(x) = ax + b$ is a bijection of $G$ if and only if $b \in G$ and
  $a \in \mathbb{F}_4$.
- **Note**: $a = 0 \in \mathbb{F}_4$ must be excluded (matching the nontrivial
  multiplicative subgroup condition $a \in \mathbb{F}_{q'}^\ast$ in the proof of Proposition 21,
  `ISIT.tex:516`).
- **Counterexample (`Papers.arxiv_2405_08112.erratum3_example22_zero_not_bij`)**: Taking
  $a = 0 \in \mathbb{F}_4$ and $b = 0 \in G$ gives the constant zero map, which is not a
  bijection on the $4$-element subgroup $G$.
- **Formalization**: Including $a \neq 0$ in both Proposition 21 and Example 22
  (`Papers.arxiv_2405_08112.prop19_bij_addSubgroup_iff` and
  `Papers.arxiv_2405_08112.example20_repaired_bij_iff` in `AdditiveSubgroups.lean`).

---

### 4. Transposed Pair-Stabilizer Indices in Equation (2) (`ISIT.tex:549-553`) and Example 25 (`ISIT.tex:558-567`)

- **Compiled source statements**:
  - Equation (2) (`ISIT.tex:551-552`) writes $A_{ij} \in H_{ij}:=
    \{a \in \mathbb{F}_q \mid a G_i \subseteq G_j\}$ for an affine map $T(x) = Ax + b$ fixing
    $\prod_k G_k$. Since evaluating $T(v_i e_i) = v_i A_{\bullet, i}$ has $j$-th coordinate
    $A_{ji} v_i \in G_j$, the true condition is $A_{ji} \in H_{ij}$ (equivalently
    $A_{ij} \in H_{ji}$).
  - Example 25 (`ISIT.tex:560-564`) defines $G_1, G_2, G_3 \le
    \mathbb{F}_{16}$ of sizes $8, 4, 2$ and prints the transposed array $(H_{ji})$ in place of
    $(H_{ij})$ (for example printing $H_{12} = \alpha^{-1} \mathbb{F}_4$, $H_{13} = G_1$,
    $H_{23} = G_2$, whereas $|G_1| > |G_2| > |G_3|$ forces $H_{12} = H_{13} = H_{23} = \{0\}$).
- **Counterexamples (`Papers.arxiv_2405_08112.erratum4_eq24_transposed_counterexample`,
  `Papers.arxiv_2405_08112.erratum4_example25_printed_table_transposed`)**: Over
  $\mathbb{F}_{16}$ with `ex23G` ($G_0, G_1, G_2$ in $0$-based indexing), the matrix
  $A = \begin{pmatrix} 1 & 0 & 1 \\ 0 & 1 & 0 \\ 0 & 0 & 1 \end{pmatrix}$ preserves
  $G_0 \times G_1 \times G_2$ while $A_{0,2} = 1 \notin H_{0,2} = \{0\}$, and the computed pair
  stabilizers satisfy $H_{01} = H_{02} = H_{12} = \{0\}$ whereas $H_{10} = \alpha^{-1}\mathbb{F}_4$,
  $H_{20} = G_0$, and $H_{21} = G_1$.
- **Formalization**: Formalized with exact index order in
  `Papers.arxiv_2405_08112.eq24_corrected_entry_mem_addPairStabilizer`,
  `Papers.arxiv_2405_08112.eq24_corrected_entry_mem_addPairStabilizer'`, and all nine table
  identities `addPairStabilizer_ex23G_00..22` in `AdditiveSubgroups.lean`.

---

### 5. Characteristic-$2$ Expansion Typo and Missing Diagonal Permutations in Example 26 (`ISIT.tex:569-577`)

- **Compiled source statement (`ISIT.tex:569-577`)**: For $G_1, G_2, G_3 \subset \mathbb{F}_{16}$
  and $L = \{x_1^2, x_1 x_2, x_1, x_2, 1\}$, `ISIT.tex:575` writes
  $T(x_1^3) = a^2 x_1^2 + ab x_1 x_2 + ac x_1 x_3 + bc x_2 x_3 + b^2 x_2^2 + c^2 x_3^2$
  and concludes at `ISIT.tex:576` that the only affine permutations of $L(\mathcal{A})$ are the
  pure translations $T(x) = x + b$ ($b \in \mathcal{A}$).
- **Discrepancies**:
  1. $x_1^3 \notin L$: the tested monomial is $x_1^2$, and in $\mathbb{F}_{16}$
     ($\mathrm{char} = 2$) all cross terms $ab x_1 x_2 + ac x_1 x_3 + bc x_2 x_3$ vanish, so
     $T(x_1^2) = a^2 x_1^2 + b^2 x_2^2 + c^2 x_3^2 \equiv a^2 x_1^2 + b^2 x_2^2 + c^2 x_3
     \pmod{I_{\mathcal{A}}}$; the condition $c = 0$ comes from $c^2 x_3 \notin \mathrm{Span}(L)$
     rather than from $ac x_1 x_3$.
  2. Since $H_{11} = \mathbb{F}_2$, $H_{22} = \mathbb{F}_4$, and $H_{33} = \mathbb{F}_2$, every
     diagonal matrix $A = \mathrm{diag}(1, d, 1)$ with $d \in \mathbb{F}_4^\ast$ preserves
     $\mathcal{A}$ and maps $L$ onto $\mathrm{Span}(L)$, giving three valid linear parts rather
     than just $I_3$.
- **Counterexamples (`Papers.arxiv_2405_08112.erratum5_example26_char2_formula_counterexample`,
  `Papers.arxiv_2405_08112.erratum5_example26_nontrivial_diag_affinePerm`)**: For
  $a = 1, b = \alpha_{16}^{-1} \in H_{10}, c = 0$, the invertible matrix
  $A = \begin{pmatrix} 1 & \alpha_{16}^{-1} & 0 \\ 0 & 1 & 0 \\ 0 & 0 & 1 \end{pmatrix}$
  satisfies all standing conditions ($A_{ij} \in H_{ji}$ and $T(\mathcal{A}) = \mathcal{A}$), yet
  both $T(x_0^2)$ and $T(x_0^3)$ differ from the printed polynomial; furthermore,
  $A = \mathrm{diag}(1, \alpha_{16}^5, 1) \neq I_3$ is a valid affine permutation of $L(\mathcal{A})$.
- **Formalization**: Exact characterization
  `Papers.arxiv_2405_08112.example24_repaired_isAffinePermutation_iff` in
  `AdditiveSubgroups.lean`: $T(x) = Ax + b$ is an affine permutation of $L(\mathcal{A})$ if and
  only if $b \in \mathcal{A}$ and $A = \mathrm{diag}(1, d, 1)$ for some $d \in \mathbb{F}_4^\ast$.

## Source & Attribution

- **Title**: *On the affine permutation group of certain decreasing Cartesian codes*
- **Author(s)**: Eduardo Camps-Moreno, Hiram H. López, Eliseo Sarmiento, Ivan Soprunov
- **Copyright**: Copyright © 2024 Eduardo Camps-Moreno, Hiram H. López, Eliseo Sarmiento, Ivan Soprunov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.08112v1 (`arXiv:2405.08112v1`, 2024-05-13); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This Lean 4 formalization covers **100% of the compiled mathematical definitions, remarks,
examples, lemmas, propositions, theorems, and corollaries** in
`ISIT.tex` (`arXiv:2405.08112v1`, 2024-05-13), built over canonical
shared carriers from `Mathlib`, `TauCeti`, and `PaperLib` strictly **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

Five local statement discrepancies in `ISIT.tex` (omitted hypotheses, index transpositions, and a
characteristic-$2$ expansion typo) are paired with concrete counterexamples under standard Lean axioms
in `Papers/arxiv_2405_08112/Errata.lean` and proved under their sharp amended hypotheses in
`MultiplicativeSubgroups.lean` and `AdditiveSubgroups.lean`; see
[Formalization Notes](#formalization-notes) for details.

---

## Module Architecture

### Reusable `PaperLib` Foundations

| Module | Mathematical Content |
|:--- |:--- |
| `PaperLib.Combinatorics.Enumerative.PadicDigitOrder` | Base-$p$ digitwise partial order `Nat.padicDigitLE`, carry-free addition/subtraction, Lucas's binomial criterion, and Pardue's multinomial non-divisibility criteria |
| `PaperLib.InformationTheory.Coding.CartesianCode` | Monomial Cartesian evaluation codes `CodingTheory.cartesianCode`, `IsDivisibilityClosed`, Combinatorial Nullstellensatz dimension theorem, canonical reduced remainders `cartesianReduce`, and `TauCeti.permutationAut` bridge |

### Paper Formalization (`Papers.arxiv_2405_08112`)

| Module | Source Coverage (`ISIT.tex`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2405_08112.Defs` | Section II (lines 93–168), LTA and $p$-Borel defs (lines 182, 225–235) | `vanishingIdeal_eq_span`, `cartesianEvalQuotEquiv`, `remark_two_poly_of_mem_permutationAut`, `IsAffinePermutation`, `isAffinePermutation_mem_permutationAut`, `isUnit_det_of_image_cartesianSet_eq`, `example4_not_isAffinePermutation`, `example4_not_isometry`, `HasBorelProperty`, `IsValidPBorelMovement`, `IsLStableMatrix`, `lower_triangular_affinePoly_mem_span` (built on `MvPolynomial.vanishingIdeal` and `Matrix.IsLowerTriangular`) |
| `Papers.arxiv_2405_08112.FullSpace` | Section III (lines 169–289): full-space codes $\mathcal{A} = \mathbb{F}_q^m$ | `reedMuller_cartesianCode_equiv`, `example6_reedMuller_isAffinePermutation_iff`, `example6_agl_mem_reedMullerCode`, `IsDecreasingBorel`, `theorem5_lta_subset_affinePerm`, `example10_isLStableMatrix`, `example10_isAffinePermutation`, `lStable_affinePoly_mem_span`, `theorem9_lStable_affinePerm`, `theorem9_lStable_mem_permutationAut` |
| `Papers.arxiv_2405_08112.MultiplicativeSubgroups` | Section IV (lines 292–441): multiplicative-subgroup Cartesian sets | `multSubgroupSet`, `remark10_mem_iff_pow_eq_one`, `remark10_sum_eq_zero`, `remark10_cyclic_subgroup_form`, `lemma11_affine_image_ne`, `lemma12_repaired_dot_not_mem`, `prop13_affine_fix_multSubgroups_iff`, `cor14_affine_fix_torus_iff`, `prop15_affine_fix_mixedTorus_iff`, `cor16_repaired_mixedTorus_isAffinePermutation`, `prop17_affine_fix_blockTorus_iff`, `theorem18_repaired_blockTorus_isAffinePermutation`, `theorem18_zmod5_witness` |
| `Papers.arxiv_2405_08112.AdditiveSubgroups` | Section V (lines 462–578): additive-subgroup Cartesian sets | `stabilizerSubfield`, `prop19_bij_addSubgroup`, `prop19_bij_addSubgroup_iff`, `F16`, `α16`, `isPrimitiveRoot_α16`, `example20SubfieldF4`, `example20G`, `example20_repaired_bij_iff`, `cor21_affine_fix_addSubgroup_pow_iff`, `theorem22_addSubgroup_pow_isAffinePermutation`, `addPairStabilizer`, `eq24_corrected_entry_mem_addPairStabilizer`, `addPairStabilizer_ex23G_00..22`, `example24_repaired_isAffinePermutation_iff` |
| `Papers.arxiv_2405_08112.Errata` | Concrete counterexamples for all 5 local source discrepancies | `erratum1_lemma14_counterexample`, `erratum2_cor18_singular_counterexample`, `erratum2_theorem20_singular_counterexample`, `erratum2_theorem20_non_lower_triangular_counterexample`, `erratum3_example22_zero_not_bij`, `erratum4_eq24_transposed_counterexample`, `erratum4_example25_printed_table_transposed`, `erratum5_example26_char2_formula_counterexample`, `erratum5_example26_nontrivial_diag_affinePerm` |
| `Papers.arxiv_2405_08112` | Umbrella module (`Papers/arxiv_2405_08112.lean`) | Public re-export of all five paper modules |

*(Note on `ISIT.tex` numbering: `ISIT.tex` uses a single shared theorem counter `1–26`
across Section II (Defs/Rem/Ex `1–4`), Section III (Ex `5`, Rem `6`, Thm `7`, Ex `8`, Defs `9–10`,
Thm `11`), Section IV (Rem `12`–Thm `20`), and Section V (Prop `21`–Ex `26`). In Sections IV–V,
Lean identifier prefixes use `compiled_num - 2` (`remark10` = Rem `12` through `example24` = Ex
`26`); in Section III, prefixes map as `example6` = Ex `5`, `theorem5` = Thm `7`, `example10` =
Ex `8`, and `theorem9` = Thm `11`. Exact theorem numbers and `ISIT.tex:<line>` anchors are documented
in each module header and in [Formalization Notes](#formalization-notes).)*
