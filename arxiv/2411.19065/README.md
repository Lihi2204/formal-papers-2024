# Distributed Matrix Multiplication with Straggler Tolerance over Very Small Fields

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Adrián Fidalgo-Díaz, Umberto Martínez-Peñas
- **Preprint**: `arXiv:2411.19065v1` (https://arxiv.org/abs/2411.19065)

## Formalization Notes

The notes below record verified statement discrepancies encountered while formalizing Adrián Fidalgo-Díaz and Umberto Martínez-Peñas, *Distributed matrix multiplication with straggler tolerance over very small fields* (`arXiv:2411.19065v1`), together with the proved counterexamples and amended statements in `Papers/arxiv_2411_19065/`.

### 1. Section 3, Remark 5 on Shifting Axes (`main.tex` lines 196–198)

- **Source statement (`arXiv:2411.19065v1`, `main.tex:196-198`)**:
  For a solution $(D_A, D_B)$ to Problem 1, if $d_i := \min\{a_i \mid \mathbf{a} \in D_A\} > 0$, then $D_A' := D_A - (0, \ldots, d_i, \ldots, 0)$ together with $D_B$ is claimed to give a strictly better solution in terms of the footprint bound.
- **Formalization note**:
  Because addition in Problem 1 is reduced modulo $x_i^q - x_i$ via $(\cdot)_q$ when sums reach $q$, shifting $D_A$ downward can eliminate modular wrap-arounds that previously mapped exponents below $q$, causing $\mathrm{FB}(D_A' +_q D_B) < \mathrm{FB}(D_A +_q D_B)$.
- **Counterexamples and amended statements (`Papers/arxiv_2411_19065/PolynomialCodes.lean`)**:
  - `Papers.arxiv_2411_19065.not_setFootprint_lt_shiftCoordDown_without_bound`: for $q = 3, \ell = 1$, $D_A = \{1\}, D_B = \{2\}$ satisfy `IsPolyCodeSolution 3 1 1 1 DA DB` with $\mathrm{FB}(D_A +_3 D_B) = 2$, whereas shifting $D_A$ down by $1$ gives $\mathrm{FB}(\{0\} +_3 \{2\}) = 1 < 2$.
  - `Papers.arxiv_2411_19065.not_setFootprint_lt_shiftCoordDown_two`: for $q = 5, \ell = 2$, $D_A = \{(2,0),(3,0)\}, D_B = \{(3,0),(3,1)\}$ satisfy `IsPolyCodeSolution 5 2 2 2 DA DB` with $\mathrm{FB} = 12$, whereas shifting $D_A$ down by $2$ in coordinate $0$ reduces $\mathrm{FB}$ to $4 < 12$.
  - `Papers.arxiv_2411_19065.isPolyCodeSolution_shiftCoordDown` and `Papers.arxiv_2411_19065.setFootprint_lt_shiftCoordDown`: prove both Problem 1 preservation and strict footprint improvement under the sharp coordinate-$i_0$ non-wraparound hypothesis $a_{i_0} + b_{i_0} < q$.

### 2. Section 3.2, Construction 2 (`main.tex` lines 273–284)

- **Source statement (`arXiv:2411.19065v1`, `main.tex:273-284`)**:
  Construction 2 defines $D_B := \{\mathbf{m} * \mathbf{b} \in \mathbb{N}_{<q}^\ell \mid \prod_{i=1}^\ell (q - m_i + 1 - m_i b_i) \ge F\}$ and claims Proposition 2 ensures $(D_A, D_B)$ is a solution to Problem 1.
- **Formalization note**:
  Without the per-coordinate positivity condition $m_i b_i < q_i = q - m_i + 1$, an even number of negative factors $q_i - m_i b_i < 0$ produces a positive $\mathbb{Z}$-product $\ge F$ while violating $a_i + b_i < q$ and colliding modulo $x_i^q - x_i$.
- **Counterexample and amended statement (`Papers/arxiv_2411_19065/PolynomialCodesConstructions.lean`)**:
  - `Papers.arxiv_2411_19065.not_isPolyCodeSolution_betterBoxDBUnconstrainedZ`: for $q = 7, \ell = 2, \mathbf{m} = (3, 3), F = 1$, $(6, 6)$ belongs to `betterBoxDBUnconstrainedZ 7 ![3, 3] 1` because $(5 - 6)^2 = 1 \ge 1$, causing $(1, 1) + (6, 6) \equiv (1, 1) + (0, 0) \pmod{7}$ and giving a counterexample to `IsPolyCodeSolution`.
  - `Papers.arxiv_2411_19065.betterBox_isPolyCodeSolution`: proves the orthant-guarded construction solves Problem 1.

### 3. Section 3.2, Proposition 3 (`main.tex` lines 296–324)

- **Source statement (`arXiv:2411.19065v1`, `main.tex:296-305`)**:
  Proposition 3 states for $\mathbf{m} \in \mathbb{N}_{<q}^\ell$ and $F \in \mathbb{N}$ that $|D_B(F, 1)| = \max\{0, \lfloor (q_1 - F)/m_1 \rfloor + 1\}$.
- **Formalization note**:
  At $F = 0$, the constraint $\prod (q_i - m_i b_i) \ge 0$ is vacuous on $\{b \in \mathbb{N}_{<q} : m_0 b < q_0\}$ (cardinality $q$ when $m_0 = 1$), whereas $\max\{0, \lfloor q_0/1 \rfloor + 1\} = q + 1$. Together with Construction 2's orthant guard $m_i b_i < q_i$, the recurrence requires $F \ge 1$ (and Corollary 2 inherits both repairs for $|D_B(F, 2)|$).
- **Counterexamples and amended statements (`Papers/arxiv_2411_19065/PolynomialCodesConstructions.lean`)**:
  - `Papers.arxiv_2411_19065.betterBoxDBUnconstrainedZ_card_zero_ne` and `Papers.arxiv_2411_19065.betterBoxDB_card_zero_ne`: for $q = 5, \ell = 1, \mathbf{m} = (1), F = 0$, $|D_B(0, 1)| = 5 \neq 6$.
  - `Papers.arxiv_2411_19065.card_betterBoxDB_one`, `Papers.arxiv_2411_19065.card_betterBoxDB_succ`, and `Papers.arxiv_2411_19065.card_betterBoxDB_two`: prove Proposition 3 and Corollary 2 for the orthant-guarded set for all $F \ge 1$.

### 4. Section 4, Remark 8 (`main.tex` lines 491–493)

- **Source statement (`arXiv:2411.19065v1`, `main.tex:491-493`)**:
  If $\mathbf{d}$ is zero in coordinate $i$, projecting onto $[\ell] \setminus \{i\}$ yields an algorithm with lower recovery threshold "since it uses fewer variables but maintains the footprint".
- **Formalization note**:
  Every element of $D_A$ and $D_B$ is zero in coordinate $i$, so each point footprint in $D_A +_q D_B$ carries a factor $(q - 0) = q$. Dropping coordinate $i$ divides the footprint by $q$: $\mathrm{FB}(D_A +_q D_B) = q \cdot \mathrm{FB}(D_A' +_q D_B')$, rather than preserving it. The recovery threshold nonetheless strictly decreases whenever $q \ge 2$ and the projected footprint is below $q^{\ell - 1}$.
- **Counterexample and amended statements (`Papers/arxiv_2411_19065/MatdotCodes.lean`)**:
  - `Papers.arxiv_2411_19065.remark8_footprint_not_preserved`: for $q = 3, \ell = 2, D_A = D_B = \{(0, 0), (1, 0)\}, \mathbf{d} = (1, 0)$, dropping coordinate $1$ changes the footprint from $3$ to $1 \neq 3$ while lowering the recovery threshold from $7$ to $3$.
  - `Papers.arxiv_2411_19065.setFootprint_dropCoordSet` and `Papers.arxiv_2411_19065.recoveryThreshold_dropCoordSet_lt`: prove the exact $q$-scaling relation and strict recovery-threshold improvement.

### 5. Section 4.2, Lemma 2 (`main.tex` lines 540–568)

- **Source statement (`arXiv:2411.19065v1`, `main.tex:541`)**:
  $$\mathrm{Hyp}_q(F,\ell)^* := \left\{\mathbf{a} \in \mathbb{R}^\ell : \prod_{i=1}^\ell (q - a_i) \ge F\right\}$$
  is claimed to be convex in $\mathbb{R}^\ell$.
- **Formalization note**:
  The proof uses $\log(q - a_i)$, requiring $q - a_i > 0$. Without restricting to the orthant $(-\infty, q]^\ell$, for $\ell \ge 2$ and $F > 0$ the set includes sheets with an even number of negative factors $q - a_i < 0$, and the union of these disconnected sheets is non-convex.
- **Counterexample and amended statement (`Papers/arxiv_2411_19065/MatdotHalfHyperbolic.lean`)**:
  - `Papers.arxiv_2411_19065.not_convex_realHyperbolicSetUnconstrained_two`: for $q = 4, F = 1, \ell = 2$, $(2, 2)$ and $(6, 6)$ lie in the unconstrained set while their midpoint $(4, 4)$ has product $0 < 1$.
  - `Papers.arxiv_2411_19065.convex_realHyperbolicSet`: proves convexity of `realHyperbolicSet q F ℓ` (with $a_i \le q$), yielding Proposition 6 (`le_setFootprint_minkowskiSum_self_iff`).

### 6. Section 4.2, Remark 9 on Construction 5 Specializing to Construction 4 (`main.tex` lines 599–601)

- **Source statement (`arXiv:2411.19065v1`, `main.tex:600`)**:
  Construction 5 specializes to Construction 4 by setting $\mathbf{m} = \mathbf{d}$ and $F = 0$.
- **Formalization note**:
  Construction 4 uses strict inequalities $a_i < m_i$, whereas Construction 5 uses non-strict bounds $a_i \le d_i$, so at $F = 0$ (for $2 d_i < q$) it recovers Construction 4 with $m_i = d_i + 1$.
- **Counterexample and amended statement (`Papers/arxiv_2411_19065/MatdotHalfHyperbolic.lean`)**:
  - `Papers.arxiv_2411_19065.halfHyperbolicSet_zero_ne_boxMatdotSet_self`: shows `halfHyperbolicSet 5 0 ![1] ≠ boxMatdotSet ![1]` ($\{0, 1\} \neq \{0\}$).
  - `Papers.arxiv_2411_19065.halfHyperbolicSet_zero_eq_boxMatdotSet`: proves `halfHyperbolicSet q 0 d = boxMatdotSet (fun i ↦ d i + 1)` when $1 \le q$ and $\forall i, 2 d_i < q$.

### 7. Section 4.2, Proposition 8 (`main.tex` lines 617–654)

- **Source statements (`arXiv:2411.19065v1`, `main.tex:620-651`)**:
  Defines $D(F, G, \ell)$ without $\mathbf{a} \le \mathbf{d}$ (line 620), writes unclipped $\lfloor (q - F)/2 \rfloor - \lceil (G - q + 2 d_1)/2 \rceil + 1$ for $\ell = 1$ (lines 626, 639), and writes the $\ell > 1$ recurrence with sum bounds $a = 1$ to $\lfloor (q - 1)/2 \rfloor$ (lines 627, 651).
- **Formalization note**:
  Four fixes are required for exact agreement with Construction 5 and the slice argument on lines 647–649: enforcing $\mathbf{a} \le \mathbf{d}$ (and $2(\mathbf{d} - \mathbf{a}) < q$), clipping the $\ell = 1$ upper and lower endpoints by $\min(d_0, \cdot)$ and $\max(0, \cdot)$, starting the $\ell > 1$ sum at $a = 0$, and capping it at $d_\ell$.
- **Counterexamples and amended statements (`Papers/arxiv_2411_19065/MatdotCardinality.lean`)**:
  - `Papers.arxiv_2411_19065.halfHyperbolicGenSetRaw_ne_halfHyperbolicSet`: on $q = 7, \ell = 1, \mathbf{d} = (1), F = G = 1$, omitting $\mathbf{a} \le \mathbf{d}$ gives $4 \neq 2$.
  - `Papers.arxiv_2411_19065.card_halfHyperbolicGenSet_one_unclipped_ne`: on $q = 8, \mathbf{d} = (2)$, the unclipped $\ell = 1$ formula gives $5 \neq 3$ at $(1, 1)$ and $3 \neq 2$ at $(1, 5)$.
  - `Papers.arxiv_2411_19065.halfHyperbolicGenSet_sum_to_half_ne_card`: on $q = 8, \ell = 2, \mathbf{d} = (2, 2), F = G = 1$, summing up to $\lfloor (q - 1)/2 \rfloor = 3$ gives $12 \neq 9$.
  - `Papers.arxiv_2411_19065.halfHyperbolicGenSet_sum_from_one_ne_card`: on $q = 8, \ell = 3, \mathbf{d} = (3, 3, 3), F = G = 1$ (Table 7, Row 1), starting at $a = 1$ gives $48 \neq 64$.
  - `Papers.arxiv_2411_19065.card_halfHyperbolicGenSet_one` and `Papers.arxiv_2411_19065.card_halfHyperbolicGenSet_succ`: prove the corrected closed-form and recursive cardinality identities.

### 8. Appendix B, Tables 7 and 8 (`Tables/table1_matdot.tex` lines 3, 14–15; `Tables/table2_matdot.tex` lines 3, 9–15)

- **Source statement (`arXiv:2411.19065v1`, `Tables/table1_matdot.tex:3`, `Tables/table2_matdot.tex:3`)**:
  Both captions describe the tabulated values as "Construction 5 with $d$ computed to maximize $m$ given the footprint $F$."
- **Formalization note**:
  Every printed $m$ in Tables 7 and 8 matches Construction 5 evaluated at the fixed vector $\mathbf{d} = (\lfloor (q - 1)/2 \rfloor, \ldots, \lfloor (q - 1)/2 \rfloor)$ (`(3, 3, 3)` for $q = 8$ and `(15, 15, 15)` for $q = 32$). For larger footprints, smaller choices of $\mathbf{d} \in \mathbb{N}_{<q/2}^3$ satisfy $q - 2 d_i + 2 a_i > q - 2 \lfloor (q-1)/2 \rfloor + 2 a_i$ and yield strictly larger $m$.
- **Witnesses (`Papers/arxiv_2411_19065/Tables.lean`)**:
  - Printed entries verified at fixed $\mathbf{d}$: `table7_row1`–`table7_row8` and `table8_row1`–`table8_row8`.
  - Strict non-maximality witnesses: `table7_row7_nonmaximal`, `table7_row8_nonmaximal` ($\mathbf{d} = (2, 2, 3)$ gives $m = 30 > 26$ for $F = 49, 57$), and `table8_row2_nonmaximal`–`table8_row8_nonmaximal` (e.g., for $q = 32, F = 3585$ in Row 8, $\mathbf{d} = (11, 11, 11)$ gives $m = 1326 > 176$).

## Source & Attribution

- **Title**: *Distributed matrix multiplication with straggler tolerance over very small field*
- **Author(s)**: Adrián Fidalgo-Díaz, Umberto Martínez-Peñas
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2411.19065 (`arXiv:2411.19065v1`); arXiv cs.IT (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2411.19065v1` proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No external axioms or megatheorems are assumed.

All definitions, lemmas, propositions, corollaries, constructions, remarks, lattice figures (Figures 2–3), and every row of all eight tables in Appendix B (52 rows total) from `arXiv:2411.19065v1` are formalized inside `namespace Papers.arxiv_2411_19065`.

### Additional Formalization & Domain Notes

- **Section 3 classical 1D polynomial codes (Remark 4, `main.tex` lines 192–194)**: Remark 4 assumes $m n < q$, which is needed specifically for straggler tolerance ($k + 1 < q$), whereas `classicalPoly_isOptimalPolyCodeSolution` establishes optimality for Problem 1 under the sharper condition $m n \le q$.
- **Section 3.3 Construction 3 (`main.tex` line 372)**: the text prints $0 \le F_A \le m'$ and $0 \le F_B \le n'$, whereas Tables 3–6 instantiate $F > m'$ up to $q^{m'}$; `varSep_isPolyCodeSolution` is formalized without an artificial $F_A \le m'$ cap.
- **Section 4.2 Proposition 7 (`main.tex` lines 604–610)**: Proposition 7's hypotheses ($D_A = D_B$ with $D_A +_q D_B = D_A + D_B$) do not imply $2 d_i < q$ (`exists_isMatdotSolution_minkowskiSumMod_eq_not_two_mul_lt`), yet the theorem remains true unconditionally without assuming $2 d_i < q$ (`halfHyperbolic_optimal_of_symmetric`).
- **Appendix A Complexity (`main.tex` lines 661–680)**: informal asymptotic arithmetic operation-count summary; all concrete algebraic decoding maps, recovery thresholds, and concrete numerical tables are formalized in the modules below.
- See `## Formalization Notes` for eight concrete source discrepancies where literal printed statements admit counterexamples, together with verified Lean counterexamples and amended theorems.

## Section-to-Module Mapping

| Paper Section | Lean 4 Module | Key Formalized Contents |
|:--- |:--- |:--- |
| Sections 3–4 (shared combinatorics & block matrices) | `Papers/arxiv_2411_19065/ExponentReduction.lean` | Block-matrix assembly and multiplication (`fromRowBlocks`, `fromColBlocks`, `fromRowBlocks_mul_fromColBlocks_block`, `fromColBlocks_mul_fromRowBlocks`), exponent reduction $(a)_q$ (`reduceExp`, `reduceExpVec`, `pow_reduceExp_eq`, `monomialFun_mul_eq_monomialFun_reduceExpVec`), $q$-reduced and classical Minkowski sums (`minkowskiSumMod`, `minkowskiSum`), `pointFootprint`, `setFootprint`, `recoveryThreshold`, and `hyperbolicSet`. |
| Section 2 (Preliminaries, Lemma 1, Remark 1) & Section 3, Remark 2 | `Papers/arxiv_2411_19065/FootprintBound.lean` | Quotient algebra $\mathcal{R} = \mathbb{F}_q[x_1, \ldots, x_\ell] / (x_1^q - x_1, \ldots, x_\ell^q - x_\ell)$ (`QuotientRing`, `quotientRingEvalAlgEquiv`, `reducedPolyQuotientLinearEquiv`), restricted footprint $\Delta_{q,\prec}(f)$ (`restrictedFootprint`, `footprintDelta`), Lemma 1 (`card_zeroSet_le_footprintDelta`, `card_zeroSet_le_subspaceFootprintDelta`), interpolation matrix right inverse (`interpMatrix`, `exists_rightInverse_interpMatrix`), monomial subspace footprint identity (`subspaceFootprintDelta_monomialSubspace_eq`), and downward-closed equality vs. general strict inequality (Remark 1). |
| Sections 3 & 3.1 (Multivariate polynomial codes, Problem 1, Proposition 1) | `Papers/arxiv_2411_19065/PolynomialCodes.lean` | Multivariate polynomial block encodings (`evalPolyMatrixA`, `evalPolyMatrixB`, `workerPolyProduct`), non-colliding exponents (`IsNonColliding`, `card_minkowskiSumMod_eq_mul_iff_isNonColliding`), constructive right-inverse matrix decoding (`polyDecodeBlock_eq_of_rightInverse`, `polyDecodeMatrix_eq_mul_of_rightInverse`, `exists_polyDecode_rightInverse`), uniqueness (`eq_mul_of_workerPolyProduct_eq_on_points`), Equation (4) (`polySubspaceFootprintDelta_eq`), Problem 1 (`IsPolyCodeSolution`, `IsOptimalPolyCodeSolution`, `isOptimalPolyCodeSolution_nonvacuity`), Remark 5 coordinate shifting (`shiftCoordDown`, counterexamples and adjusted formulation `setFootprint_lt_shiftCoordDown`), and Proposition 1 (`polyBoundXi`, `setFootprint_le_polyBoundXi`). |
| Sections 3.2 & 3.3 (Constructions 1–3, Propositions 2–4, Corollaries 1–3) | `Papers/arxiv_2411_19065/PolynomialCodesConstructions.lean` | Classical 1D optimality (Remark 4, `classicalPoly_isOptimalPolyCodeSolution`), Construction 1 (`boxPolyDA`, `boxPolyDB`, `boxPoly_isPolyCodeSolution`, `boxPoly_setFootprint`), Proposition 2 (`coordSpan`, `isPolyCodeSolution_of_expand_DB`), Construction 2 (`betterBoxDB`, `betterBox_isPolyCodeSolution`, plus counterexample), Proposition 3 & Corollaries 1–2 (`card_betterBoxDB_one`, `card_betterBoxDB_succ`, `card_hyperbolicSet_one`, `card_hyperbolicSet_succ`, `card_betterBoxDB_two`, `card_hyperbolicSet_two`, plus counterexamples), Construction 3 (`varSepDA`, `varSepDB`, `varSep_isPolyCodeSolution`, `varSep_setFootprint_ge`), Remark 6 (`mul_le_pow_of_isPolyCodeSolution`, `boxPolyDA_two_eq_singleton`), Proposition 4 (`card_hyperbolicSet_two_field`), Remark 7 Reed–Muller bridge over any finite field of cardinality 2 (`reedMullerCode_eq_hyperbolicSet_span`), and Corollary 3 (`card_varSepDA_two_pow`, `card_varSepDB_two_pow`). |
| Sections 4 & 4.1 (Multivariate matdot codes; Problem 2; Construction 4; Proposition 5) | `Papers/arxiv_2411_19065/MatdotCodes.lean` | Multivariate matdot block encodings (`evalMatdotMatrixA`, `evalMatdotMatrixB`, `workerMatdotProduct`), constructive right-inverse decoding of $AB = \sum_{i=1}^m A_i B_i$ (`matdotDecodeMatrix_eq_sum_of_rightInverse`, `exists_matdotDecode_rightInverse`); Problem 2 (`IsMatdotSolution`, `IsUnreducedMatdotSolution`, `IsOptimalMatdotSolution`); Remark 8 coordinate projection (`dropCoord`, `isMatdotSolution_dropCoord`, `setFootprint_dropCoordSet`, `recoveryThreshold_dropCoordSet_lt`, `remark8_footprint_not_preserved`); Construction 4 (`boxMatdotSet`, `boxMatdotTarget`, `boxMatdot_isMatdotSolution`, `boxMatdot_setFootprint_minkowskiSumMod`, `boxMatdot_two_isOptimalMatdotSolution`); and Proposition 5 (`coordSupport`, `matdot_setFootprint_two`, `matdot_setFootprint_two_of_full_support`). |
| Section 4.2 (Lemma 2, Proposition 6, Construction 5, Remark 9, Proposition 7) | `Papers/arxiv_2411_19065/MatdotHalfHyperbolic.lean` | Lemma 2 (`realHyperbolicSet`, `convex_realHyperbolicSet`, `not_convex_realHyperbolicSetUnconstrained_two`), Proposition 6 (`le_setFootprint_minkowskiSum_self_iff`), Construction 5 (`halfHyperbolicSet`, `halfHyperbolic_isMatdotSolution`, `halfHyperbolic_setFootprint_ge`), Remark 9 $F = 0$ specialization (`halfHyperbolicSet_zero_eq_boxMatdotSet`, `halfHyperbolicSet_zero_ne_boxMatdotSet_self`), and Proposition 7 (`halfHyperbolic_optimal_of_symmetric`, `halfHyperbolic_optimal_of_symmetric_subset`, `exists_isMatdotSolution_minkowskiSumMod_eq_not_two_mul_lt`). |
| Section 4.2 (Proposition 8) | `Papers/arxiv_2411_19065/MatdotCardinality.lean` | Generalized half-hyperbolic family (`halfHyperbolicGenSet`, `halfHyperbolicGenSet_self_eq`), $\ell = 0, 1, 2, 3$ and recursive cardinality formulas (`card_halfHyperbolicGenSet_zero`, `card_halfHyperbolicGenSet_one`, `card_halfHyperbolicGenSet_succ`, `card_halfHyperbolicGenSet_two`, `card_halfHyperbolicGenSet_three`), and all four Proposition 8 counterexamples (`halfHyperbolicGenSetRaw_ne_halfHyperbolicSet`, `card_halfHyperbolicGenSet_one_unclipped_ne`, `halfHyperbolicGenSet_sum_to_half_ne_card`, `halfHyperbolicGenSet_sum_from_one_ne_card`). |
| Figures 2–3 & Appendix B (Tables 1–8) | `Papers/arxiv_2411_19065/Tables.lean` | Verification of lattice plots Figure 2 (`fig2_hyperbolic_sets`) and Figure 3 (`fig3_half_hyperbolic_set`), all 52 rows across Tables 1–8 (`table1_row1`–`table8_row8`), and non-maximality witnesses for Table 7 rows 7–8 (`table7_row7_nonmaximal`, `table7_row8_nonmaximal`) and Table 8 rows 2–8 (`table8_row2_nonmaximal`–`table8_row8_nonmaximal`). |
