# NP-hardness of Testing Equivalence to Sparse Polynomials and to Constant-Support Polynomials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Omkar Baraskar, Agrim Dewan, Chandan Saha, and Pulkit Sinha,
*"NP-hardness of testing equivalence to sparse polynomials and to constant-support polynomials"*
(`arXiv:2410.12251`). All definitions, observations, claims, lemmas, propositions, theorems, and
corollaries from the compiled preprint (Sections 1–6 and Appendices A–E) are formalized and proved
unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *NP-hardness of testing equivalence to sparse polynomials and to constant-support polynomials*
- **Author(s)**: Omkar Baraskar, Agrim Dewan, Chandan Saha, Pulkit Sinha
- **Copyright**: Copyright © 2024 Omkar Baraskar, Agrim Dewan, Chandan Saha, Pulkit Sinha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.12251 (`arXiv:2410.12251v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Formalized Results

All public declarations live in `namespace Papers.arxiv_2410_12251` and are exported via
`Papers/arxiv_2410_12251.lean`.

| Paper Result (`arXiv:2410.12251`) | Lean Declaration(s) | Scope |
| :--- | :--- | :--- |
| **Theorem 1(1)** ($\mathrm{ETsparse}$ NP-hard) | `theorem_etSparse_npHard_nonHomog`, `theorem_etSparse_npHard_nonHomog_direct` | Every field `F` (char 0, odd prime `p`, char 2), unary exponents |
| **Theorem 1(2)** (Homogeneous $\mathrm{ETsparse}$ NP-hard) | `theorem_etSparse_npHard_homog`, `theorem_etSparse_npHard_homog_direct` | Every field `F`, homogeneous polynomials, unary exponents |
| **Theorem 2(1)–(2)** ($s^{1/3 - \varepsilon}\text{-gap-}\mathrm{ETsparse}$ NP-hard) | `theorem_gapETsparse_npHard_nonHomog`, `theorem_gapETsparse_npHard_homog` | Every field `F` and every constant $\varepsilon \in (0, 1/3)$ |
| **Corollary 1.1(1)–(2)** ($s^{1/3 - \varepsilon}$ inapproximability of $\mathrm{ETsparse}$) | `corollary_sparseOrbitComplexity_approx_npHard_nonHomog`, `corollary_sparseOrbitComplexity_approx_npHard_homog` | Every field `F` and every $\varepsilon \in (0, 1/3)$ (general and homogeneous) |
| **Theorem 3** ($\mathrm{ETsupport}$ & $(\sigma+1)$-to-$\sigma$ promise NP-hard) | `theorem_etSupport_npHard`, `theorem_etSupport_npHard_direct`, `theorem_promiseETsupport_npHard`, `theorem_etSupport_npHard_charZero_unary`, `theorem_promiseETsupport_npHard_charZero_unary` | Every constant $\sigma \ge 5$ (even and odd), every field `F` with $\mathrm{char}(F) = 0$ or $\mathrm{char}(F) > \sigma + 1$ (binary exponents; unary exponents in char 0) |
| **Theorem 4(1)–(2)** ($\mathrm{SETsparse}$ & $s^{1/3-\varepsilon}\text{-gap-}\mathrm{SETsparse}$ NP-hard) | `theorem_setSparse_npHard`, `theorem_setSparse_npHard_direct`, `theorem_gapSETsparse_npHard` | Every integral domain `R` (`[CommRing R] [IsDomain R]`, including every field and `ℤ`) and every $\varepsilon \in (0, 1/3)$ |
| **Corollary 1.2** ($s^{1/3-\varepsilon}$ inapproximability of $\mathrm{SETsparse}$) | `corollary_shiftSparseComplexity_approx_npHard` | Every integral domain `R` and every $\varepsilon \in (0, 1/3)$ |
| **Claims 2.1 & 2.2** (Divisibility sparsity & full-support lower bounds) | `polySparsity_ge_of_linearForm_pow_dvd`, `polySupport_prod_linearForm_pow_ge` | Arbitrary fields under the paper's exact characteristic/exponent hypotheses |
| **Observations 2.1–2.6** (Degree separation & linear/affine power sparsity) | `degreeSet_linearSubst`, `polySparsity_add_of_degreeSeparated`, `polySparsity_linearForm_pow_charZero`, `polySparsity_linearForm_pow_charP`, `polySparsity_linearForm_ge_two_pow`, `polySparsity_affineForm_pow_ge` | Arbitrary integral domains and fields |
| **Non-degenerate witnesses** | `witness_etSparse_nonHomog`, `witness_etSparse_homog`, `witness_gapETsparse`, `witness_etSupport`, `witness_setSparse` | Unconditional concrete instances over `ℚ`, `ℤ`, `ZMod 2`, and `ZMod 7` |

## Module Structure

- `Papers/arxiv_2410_12251/Defs.lean`: sparsity (`polySparsity`), support (`polySupport`),
  degree separation, affine/linear/shift substitutions, sparse polynomial representations
  (`SparsePoly`, unary/binary encodings), the six problems (`ETsparseSet`,
  `HomogeneousETsparseSet`, `GapETsparse`, `HomogeneousGapETsparse`, `ETsupportSet`,
  `PromiseETsupport`, `SETsparseSet`, `GapSETsparse`), and normalized 3-CNF (`Norm3CNF`).
- `Papers/arxiv_2410_12251/Prelims.lean`: Section 2 Observations 2.1–2.6, Lucas/good-degree
  arithmetic (`GoodBinomDeg`), homogeneous translation elimination, and variable-disjoint
  multiplicativity.
- `Papers/arxiv_2410_12251/PrelimsBounds.lean`: higher-order 3-variable linear and 2-variable
  affine power lower bounds in char 0, odd prime `p`, and char 2, plus Claims 2.1 and 2.2.
- `Papers/arxiv_2410_12251/Norm3CNF.lean`: polynomial-time 3-CNF normalization, exact-3-SAT
  (`EUThreeSAT`) reductions, canonical sparse-polynomial builders, direct ring-encoding lifts,
  and the approximation-to-decision bridge (`P_eq_NP_of_isMinApprox_of_canonicalGapReduction`).
- `Papers/arxiv_2410_12251/AlgebraHelpers.lean`: shared total-degree, linear-independence, and
  Frobenius sparsity-multiplicativity lemmas.
- `Papers/arxiv_2410_12251/ETSparseCore.lean` & `ETSparseNonHomog.lean`: non-homogeneous
  $\mathrm{ETsparse}$ (Section 3.1–3.3, 3.5.1–3.5.2, Appendix A.1, Theorem 1(1)).
- `Papers/arxiv_2410_12251/ETSparseHomogCore.lean`, `ETSparseHomogRep.lean`, &
  `ETSparseHomog.lean`: homogeneous $\mathrm{ETsparse}$ (Section 3.4, 3.5.3–3.5.4, Appendix B–C,
  Theorem 1(2)).
- `Papers/arxiv_2410_12251/GapETSparseNonHomog.lean` & `GapETSparseHomog.lean`: non-homogeneous
  and homogeneous $\mathrm{Gap\text{-}ETsparse}$ and inapproximability (Section 4, Appendix A.2,
  Theorem 2, Corollary 1.1).
- `Papers/arxiv_2410_12251/ETSupportDefs.lean`, `ETSupportCore.lean`, & `ETSupport.lean`:
  constant-support equivalence testing for all $\sigma \ge 5$ (Section 5, Appendix D, Theorem 3).
- `Papers/arxiv_2410_12251/SETsparseCore.lean` & `SETsparse.lean`: shift equivalence to sparse
  polynomials and gap inapproximability over arbitrary integral domains (Section 6, Appendix E,
  Theorem 4, Corollary 1.2).

## Formalization Notes

- **Characteristic-2 variable-gadget shift lemma (`SparseShift.tex:138-144`, `arXiv:2410.12251`)**:
  In Section 6.1 (`Lemma: Qi sparsity analysis: shift char 2`), the literal statement writes that
  for a characteristic-2 field $\mathbb{F}$ and any shift $\mathbf{b} \in \mathbb{F}^{|\mathbf{z}|}$
  with $\mathbf{b}_{|x_0} = 0$, $\mathcal{S}(Q_i(\mathbf{z}+\mathbf{b})) = d_2 + 2$ for every
  $i \in [n]$. While this equality holds identically over $\mathbb{F}_2$ (where every element lies
  in $\{0, 1\}$), over larger characteristic-2 fields or integral domains a shift coordinate
  $\mathbf{b}_{|x_i} \notin \{0, 1\}$ makes both $x_i + \mathbf{b}_{|x_i}$ and
  $x_i + \mathbf{b}_{|x_i} + 1$ have nonzero constant terms, giving sparsity $2d_2 + 2$ instead of
  $d_2 + 2$.
  - **Counterexample**: `Papers.arxiv_2410_12251.counterexample_qi_shift_char2_literal` exhibits
    this concretely over the characteristic-2 integral domain `Polynomial (ZMod 2)` with $n = 1$,
    $d_2 = 1$, $b(x_0) = 0$, and $b(x_1) = T \notin \{0, 1\}$, where
    $\mathcal{S}(Q_1(\mathbf{z}+\mathbf{b})) = 4 \ne 3 = d_2 + 2$.
  - **Sharp repair and downstream preservation**: `Papers.arxiv_2410_12251.qi_shift_char2_sparsity`
    (and the unified `Papers.arxiv_2410_12251.set_qi_sparsity_analysis`) proves the exact
    characterization over every characteristic-2 integral domain: for $d_2 \ge 1$ with
    `GoodBinomDeg R d₂` and $b(x_0) = 0$,
    $\mathcal{S}(Q_i(\mathbf{z}+\mathbf{b})) \ge d_2 + 2$, with equality if and only if
    $b(x_i) \in \{0, 1\}$, and $\mathcal{S}(Q_i(\mathbf{z}+\mathbf{b})) = 2d_2 + 2$ otherwise.
    All downstream results (Propositions 6.3–6.4, Lemma 6.6, Theorem 4, and Corollary 1.2) hold
    verbatim over every integral domain of arbitrary characteristic, including every field of
    characteristic 2.
