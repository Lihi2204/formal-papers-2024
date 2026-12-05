# The hierarchies of identities and closed products for multiple complexes

Lean 4 formalization of the mathematical results in Daniel Levin and Alexander Zuevsky,
*The hierarchies of identities and closed products for multiple complexes*.

## Formalization Notes

All citations below refer to the compiled LaTeX source
`identZ.tex` of Daniel Levin and Alexander Zuevsky,
*The hierarchies of identities and closed products for multiple complexes*
(`arXiv:2405.16271`, dated 2026-03-05 in `SOURCE_LICENSE.txt`; version number not recorded in
`SOURCE_LICENSE.txt`).

### 1. Section 4.3, Case 1, Condition 2 (`identZ.tex`, lines 2998–3037): missing multiplicity condition $q_s \ge 2$

- **Compiled statement**: For a product
  $\left(\ldots, (d_a^{p_i}\phi)_i^{q_i}, \ldots\right)$ with $1 \le q_i \le q(p_i, \phi)$
  (lines 2998–3008), condition 2 (line 3036) states that the product is $d_a$-closed whenever
  $d_a^{p_s+1}\phi, d_a^{p_s}\phi \in \mathcal{I}(2)$.
- **Note**: In the Leibniz expansion (lines 3016–3024), differentiating one factor in the
  $s$-th block replaces one copy of $d_a^{p_s}\phi$ by $d_a^{p_s+1}\phi$, leaving $q_s - 1$
  remaining copies of $d_a^{p_s}\phi$. When $q_s = 1$, no copy of $d_a^{p_s}\phi$ remains in
  that summand, so the distributed pair vanishing condition
  $d_a^{p_s+1}\phi, d_a^{p_s}\phi \in \mathcal{I}(2)$ does not apply and the derivative need not
  vanish.
- **Counterexample**: `Papers.arxiv_2405_16271.exists_counterexample_block_self_pair_card_one`
  in `Counterexamples.lean` constructs the commutative $\mathbb{Q}$-algebra
  $A = \mathbb{Q}[x_0, x_1, x_2] / (x_1^2, x_1 x_2, x_2^2)$ with derivation
  $D = x_1 \partial_0 + x_2 \partial_1$ satisfying $D^3 = 0$, $p(\phi) = 3$ for $\phi = x_0$,
  $(D\phi)^2 = 0$, $\{D^2\phi, D\phi\} \in \mathcal{I}(2)$, and closed completion on $\{0\}$, yet
  $D(D\phi) = D^2\phi = x_2 \neq 0$ for the single-slot product ($q_1 = 1$).
- **Formalized statement**: Assuming $2 \le q_s$ for every block $s$ yields closedness; proved in
  `Papers.arxiv_2405_16271.apply_multiProd_eq_zero_of_block_self_pair` (`SingleClosed.lean`).

### 2. Section 4.3, Case 2, Condition 2 (`identZ.tex`, lines 3052–3102): order inequality $2p_i \ge p(\phi)$ does not substitute for a maximal-power bound

- **Compiled statement**: For paired blocks
  $\left(\ldots, (d_a^{p_i}\phi)_i^{q_i}, \ldots, (d_a^{p_i-1}\phi)_j^{r_i}, \ldots\right)$,
  Condition 2 (line 3101) asserts $d_a$-closedness when $p_i + 1 = p(\phi)$, $p_i = p_s$, and
  $2p_i \ge p_i(\phi)$ (where $p_i(\phi)$ is not separately defined and appears to mean $p(\phi)$).
- **Note**: In the second sum of the Leibniz expansion (lines 3091–3095), differentiating a
  factor $d_a^{p_s - 1}\phi$ produces an additional copy of $d_a^{p_s}\phi$, giving $q_i + 1$
  copies of $d_a^{p_s}\phi$ (or $\sum_{i \in J} q_i + 1$ copies across blocks with $p_i = p_s$).
  Even when $p_1 + 1 = p(\phi)$ and $2p_1 \ge p(\phi)$ (e.g. $p_1 = 1$, $p(\phi) = 2$), the
  resulting term need not vanish unless the total multiplicity of $d_a^{p_s}\phi$ reaches its
  distributed maximal power $q(p_s, \phi)$.
- **Counterexample**: `Papers.arxiv_2405_16271.exists_counterexample_paired_block_order_ineq`
  in `Counterexamples.lean` constructs the commutative $\mathbb{Q}$-algebra
  $A = \mathbb{Q}[x_0, x_1] / (x_0^3, x_0^2 x_1, x_0 x_1^2, x_1^3)$ with derivation
  $D = x_1 \partial_0$ satisfying $D^3 = 0$, $p(\phi) = 2$ for $\phi = x_0$,
  $D\phi = x_1 \neq 0$, distributed maximal powers $q(\phi) = q(D\phi) = 3$, nonzero initial
  product $D\phi \cdot \phi = x_1 x_0 \neq 0$, and closed completion on $\{0, 1\}$, yet
  $D(D\phi \cdot \phi) = x_1^2 \neq 0$ despite $p_1 + 1 = 2 = p(\phi)$ and $2p_1 = 2 \ge p(\phi)$.
- **Amended statements**: Requiring a matching-order block (or matching-order subfamily $J$)
  reaching the distributed maximal power $q(p_s, \phi)$ recovers closedness; proved in
  `Papers.arxiv_2405_16271.apply_multiProd_eq_zero_of_paired_block_matching_order` and
  `Papers.arxiv_2405_16271.apply_multiProd_eq_zero_of_paired_block_matching_sum`
  (`SingleClosed.lean`).

### 3. Section 5.1, Case 3 (`identZ.tex`, lines 3264–3286): missing global operator relation $d_a \circ d_{\bar a} = 0$

- **Compiled statement**: Assuming $d_a\phi, \psi \in \mathcal{I}(2)$ and the pointwise equalities
  $d_a d_{\bar a}\phi = d_{\bar a} d_a\phi = 0$, lines 3270–3286 assert that
  $d_a(\ldots, d_{\bar a}\phi, \ldots, \psi, \ldots) = 0$ by rewriting the second Leibniz term as
  $(\ldots, d_a\phi, \ldots, d_{\bar a}\psi, \ldots)$ and applying `\eqref{perdozo}`.
- **Note**: Applying the Leibniz rule directly to
  $d_a(\ldots, d_{\bar a}\phi, \ldots, \psi, \ldots)$ produces
  $(\ldots, d_a d_{\bar a}\phi, \ldots, \psi, \ldots) + (\ldots, d_{\bar a}\phi, \ldots, d_a\psi, \ldots)$.
  Swapping $d_a$ and $d_{\bar a}$ across the two factors to obtain
  $-(\ldots, d_a\phi, \ldots, d_{\bar a}\psi, \ldots)$ relies on the global operator identity
  $d_a \circ d_{\bar a} = 0$ (as assumed explicitly in Case 2 on line 3249) rather than only on
  the pointwise vanishing $d_a d_{\bar a}\phi = d_{\bar a} d_a\phi = 0$.
- **Counterexample**: `Papers.arxiv_2405_16271.exists_counterexample_twoElem_case3` in
  `Counterexamples.lean` constructs the commutative differential bicomplex over $\mathbb{Q}$,
  $A = \mathbb{Q}[x_0, x_1, x_2, x_3, x_4] / (x_1 x_2, x_4 x_2, x_2^2, x_4^2, x_3^2, x_1^2, x_1 x_4)$,
  with commuting derivations $d_a = x_2 \partial_0 + x_4 \partial_1$ and
  $d_{\bar a} = x_3 \partial_0$ satisfying $d_a^2 = d_{\bar a}^2 = 0$,
  $d_a d_{\bar a} = d_{\bar a} d_a$, distributed maximal power $2$ on $d_a x_0, d_{\bar a} x_0, x_1$,
  $\{d_a x_0, x_1\} \in \mathcal{I}(2)$, nonzero initial product $d_{\bar a} x_0 \cdot x_1 = x_3 x_1 \neq 0$,
  and $d_a d_{\bar a} x_0 = d_{\bar a} d_a x_0 = 0$, yet $d_a(d_{\bar a} x_0 \cdot x_1) = x_3 x_4 \neq 0$.
- **Formalized statement**: Adding the global relation `IsZeroProduct d a a.opp`
  ($d_a \circ d_{\bar a} = 0$, together with closed completions for $d_a$ and $d_{\bar a}$)
  recovers the swap identity (`multiProd_swap_deriv_of_isZeroProduct`) and closedness; proved in
  `Papers.arxiv_2405_16271.closed_twoElem_oppDiff_of_vanishesPair` (`TwoAndThreeClosed.lean`).

### 4. Section 5.3, Case 2 (`identZ.tex`, lines 3334–3379): missing distinct-block or multiplicity $q_j \ge 2$ condition

- **Compiled statement**: For a multi-block product
  $\left(\ldots, (d_a^{p_i}\phi_i)^{q_i(p_i)}, \ldots, (\phi_j)^{q_j}, \ldots\right)$ with
  $1 \le i \le k$, $1 \le j \le k'$, and $1 \le q_j < q(\phi_j)$ (lines 3338–3350), Case 2
  (lines 3377–3379) states that the product is $d_a$-closed when $p_i + 1 = p(\phi_i)$,
  $p_i \ne 1$, and $d_a\phi_i, \phi_j \in \mathcal{I}(2)$.
- **Note**: In the Leibniz expansion, differentiating the single copy of $\phi_1$ in an
  undifferentiated block with $k' = 1$ and $q_1 = 1$ replaces $\phi_1$ by $d_a\phi_1$, leaving
  zero remaining copies of $\phi_1$ (and no other undifferentiated block $\phi_{j'}$ with $j' \ne 1$)
  in that summand. Thus the distributed pair condition $\{d_a\phi_1, \phi_1\} \in \mathcal{I}(2)$
  does not apply and the derivative need not vanish.
- **Counterexample**: `Papers.arxiv_2405_16271.exists_counterexample_singleDiff_blocks_case2`
  in `BlockCounterexamples.lean` constructs the commutative $\mathbb{Q}$-algebra
  $A = \mathbb{Q}[a, b, c, x, y] / (a^2, ab, ac, b^2, bc, c^2, x^2, xy, y^2)$ with derivation
  $D = b\partial_a + c\partial_b + y\partial_x$: for $\phi = a$ ($p_1 = 2 \ne 1$, $p(\phi) = 3$,
  $D^2\phi = c \neq 0$) and $\psi = x$ ($q_1 = 1$, $p(\psi) = 2$, $D\psi = y \neq 0$), all
  factors have distributed maximal power $2$, $\{D\psi, \psi\} \in \mathcal{I}(2)$, the initial
  product $D^2\phi \cdot \psi = c x \neq 0$, and the completion is closed, yet
  $D(D^2\phi \cdot \psi) = c y \neq 0$.
- **Formalized statement**: Requiring for each undifferentiated block $s'$ either a distinct
  nonempty undifferentiated block $s'' \ne s'$ with $(D\psi_{s'}, \psi_{s''}) \in \mathcal{I}(2)$
  or intra-block multiplicity $2 \le q_{s'}$ with $(D\psi_{s'}, \psi_{s'}) \in \mathcal{I}(2)$
  yields closedness; proved in `Papers.arxiv_2405_16271.closed_singleDiff_blocks_case2`
  (`MultiClosed.lean`).

### 5. Section 5.4, Conditions 1 and 2 (`identZ.tex`, lines 3461–3493): existential block quantification vs. universal / sum-bound conditions

- **Compiled statement**: For a multi-block product
  $\left(\ldots, (d_{a_{n,i}}^{p_{n,i}} \cdots d_{a_{1,i}}^{p_{1,i}} \phi_i)_i^{q(\mathbf{p}_{n,i}, \mathbf{a}_{n,i})}, \ldots\right)$
  with $1 \le i \le k \le l$, lines 3463–3493 assert that
  $d_{a_{n+1}}^{p_{n+1}}(\cdots) = 0$ if either (1) there exists a single block $i$ whose
  differential order bound is reached (lines 3475–3485), or (2) there exist distinct indices
  $i \ne j$ whose extended/target differential multi-indices coincide (lines 3488–3492).
- **Note**: Under the iterated Leibniz rule, $d_{a_{n+1}}^{p_{n+1}}$ distributes over all
  active blocks in the product. An order bound or matching condition on a single block $i$ leaves
  the remaining blocks unconstrained, and for Condition 2 a matching target block $j$ forces
  vanishing of the term differentiated in block $i$ only when the multiplicity of block $j$ is one
  below its distributed maximal power.
- **Counterexamples** (`BlockCounterexamples.lean`):
  - `Papers.arxiv_2405_16271.exists_counterexample_multiDiff_cond1` constructs, for any $r \ge 1$,
    the commutative $\mathbb{Q}$-algebra
    $A = \mathbb{Q}[x_0, x_1, x_2] / (x_0^2,\; x_1^u x_2^v \text{ for } u + v = r + 1)$ with
    $d_a = x_2 \partial_1$ and factors $(\phi_0, \phi_1) = (x_0, x_1^r)$: both factors have
    finite maximal differential orders ($1$ and $r + 1$) and distributed maximal power $2$, the
    initial product $x_0 x_1^r \neq 0$, and block $0$ satisfies `HasMaxDiffOrder (d a) φ₀ 1`
    (hence order $\le r$), yet $d_a^r(x_0 \cdot x_1^r) = r!\, x_0 x_2^r \neq 0$.
  - `Papers.arxiv_2405_16271.exists_counterexample_multiDiff_cond2` constructs the commutative
    $\mathbb{Q}$-algebra
    $A = \mathbb{Q}[x_0, x_1, x_2] / (x_0^3, x_0^2 x_1, x_0^2 x_2, x_1^2, x_1 x_2, x_2^2)$ with
    $d_a = x_1 \partial_0 + x_2 \partial_1$ and factors $(\phi, d_a\phi)$: both factors have
    finite maximal differential orders ($3$ and $2$) and distributed maximal powers ($3$ and $2$),
    the initial product $x_0 x_1 \neq 0$, and differentiating block $0$ matches block $1$ at
    maximal distributed power $2$, yet $d_a(\phi \cdot d_a\phi) = x_0 x_2 \neq 0$.
- **Amended statements**:
  - For arbitrary $r = p_{n+1}$, `Papers.arxiv_2405_16271.closed_multiDiff_blocks_of_sum_bound`
    (`MultiClosed.lean`) proves vanishing under the sharp order-sum bound
    $\sum_{s \in I} |B_s| \cdot (m_s - 1) < r$ (generalizing the per-slot theorem
    `pow_apply_multiProd_eq_zero_of_sum_pred_lt`).
  - For $r \ge 1$, `Papers.arxiv_2405_16271.closed_multiDiff_blocks_of_deriv_eq_zero` and
    `Papers.arxiv_2405_16271.closed_multiDiff_blocks_of_match_or_vanish` (`MultiClosed.lean`)
    prove vanishing when every nonempty block is either annihilated by $d_a$ or shifted by $d_a$
    into a distinct block sitting one below its distributed maximal power.

## Source & Attribution

- **Title**: *The hierarchies of identities and closed products for multiple complexes*
- **Author(s)**: Daniel Levin, Alexander Zuevsky
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2405.16271 (`arXiv:2405.16271`, `identZ.tex`, dated 2026-03-05 in `SOURCE_LICENSE.txt`; version number not recorded in `SOURCE_LICENSE.txt`); arXiv math.FA (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All compiled formalizable definitions, Theorem 1
  and its closed-product Corollary (Section 2), all identity families in Sections 3.1–3.6, all single-element closed-product families in Sections 4.1–4.4, all
  multi-element closed-product families in Sections 5.1–5.4, and Lemma 1 with its differential quotient and grading-restriction constructions in
  Section 6 are formalized inside `namespace Papers.arxiv_2405_16271`.
  Five statement discrepancies in Sections 4.3, 5.1, 5.3, and 5.4 are repaired with sharp
  hypotheses and accompanied by compiling characteristic-zero (`ℚ`-algebra) counterexamples in
  `Counterexamples.lean` and `BlockCounterexamples.lean`; see `## Formalization Notes`.
- **Canonical carriers**: Derivations are modeled by `TauCeti.derivationLieAlgebra R A` (and
  descended to quotients via `TauCeti.derivationQuotientHom` and
  `TauCeti.stableDerivations`), associative `l`-ary multilinear products by
  `MultilinearMap.mkPiAlgebraFin R l A`, internal multi-gradings by `GradedAlgebra` /
  `SetLike.GradedMonoid` and `TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece`, and defining
  ideals by `TwoSidedIdeal`.

## Section-to-Module Map

| Source section (`identZ.tex`) | Lean module (`Papers/arxiv_2405_16271/`) | Main declarations |
|:--- |:--- |:--- |
| Section 2: multi-indices, `l`-ary product, Leibniz rule `\eqref{leibniz}`, commutation relations `\eqref{roda}`, ideals `\mathcal{I}(q)`, completions, maximal orders & words (`\eqref{pirdos}`, `\eqref{pirdo}`) | `Defs.lean` | `MultiIndex`, `shiftIndex`, `multiProd`, `deriv_map_multiProd`, `IsHomogeneousDiff`, `DiffDir`, `SatisfiesCommRel`, `IsZeroProduct`, `IsDistributedIdeal`, `VanishesWhenDistributed`, `VanishesPair`, `HasDistributedMaxPower`, `IsClosedCompletion`, `HasMaxDiffOrder`, `DiffWord`, `evalDiffWord`, `IsAdmissibleWord` |
| Section 2: slot-distributed word actions and commutation normal forms | `WordActions.lean` | `dirSeqToWord`, `consDir`, `applyWordTuple`, `slotWords`, `slotDirSeq`, `iterated_deriv_comm_of_satisfiesCommRel`, `evalDiffWord_eq_smul_normalForm` |
| Section 2: Theorem 1 (`\label{buldo}`, `\eqref{pordo}`, `\eqref{hier}`) and Corollary | `Hierarchy.lean` | `IsClosedProd`, `evalDiffWord_dirSeqToWord_multiProd`, `iterated_deriv_multiProd_eq_sum`, `IsSubMaxPower`, `IsAdmissibleAssignment`, `first_hierarchy_identity`, `hierarchy_identity_of_closedCompletion`, `hierarchy_identity_of_vanishesOnSlots`, `hierarchy_step_of_sum_eq_zero`, `iterated_deriv_multiProd_eq_zero_of_sum_maxOrd_lt`, `isClosedProd_of_deriv_eq_hierarchy`, `isClosedProd_of_sum_deriv_eq_zero`, `isClosedProd_multiProd_of_update_eq_zero` |
| Section 3 (`\label{porgo}`, Sections 3.1–3.6): `\eqref{perdozo}`, `\eqref{pozor}`, `\eqref{normak}`, `\eqref{normak1}`, `\eqref{porox}`, eq. (3.6), `\eqref{corex}` | `Identities.lean` | `transfer_deriv_of_vanishesPair`, `transfer_two_deriv_of_vanishesPair`, `two_nsmul_multiProd_eq_zero_of_vanishesPair_deriv`, `vanishesPair_deriv`, `vanishesPair_deriv_of_isUnit_two`, `iterated_deriv_of_vanishesPair`, `two_elements_single_deriv_*`, `second_identity_of_maxPower`, `iterated_identity_of_maxPower*`, `single_element_higher_order_identity`, `multi_element_single_deriv_identity`, `general_poly_identity`, `general_poly_second_deriv_identity`, `multiProd_eq_zero_of_totalMaxPower`, `multiProd_eq_zero_of_totalMaxOrder` |
| Section 4 (Sections 4.1–4.4): single-element closed products, `\eqref{pordon}`, paired block iterates, two-differential single-element cases, commutative power rules | `SingleClosed.lean` | `apply_multiProd_const_slots`, `apply_multiProd_eq_zero_of_const_slots`, `apply_multiProd_eq_zero_of_diff_slots`, `apply_multiProd_eq_zero_of_diff_and_base_slots`, `apply_multiProd_eq_zero_of_iterate_slots*`, `apply_multiProd_eq_zero_of_iterate_and_base_slots`, `apply_multiProd_eq_zero_of_block_*`, `apply_multiProd_eq_zero_of_block_other_vanishes`, `apply_multiProd_eq_zero_of_paired_block_*`, `apply_multiProd_eq_zero_of_opp_*`, `map_pow_comm`, `map_iterate_pow_comm`, `apply_multiProd_const_slots_comm` |
| Sections 5.1–5.2: two- and three-element closed products | `TwoAndThreeClosed.lean` | `multiProd_swap_deriv_of_isZeroProduct`, `closed_twoElem_sameDiff`, `closed_twoElem_oppDiff_direct`, `closed_twoElem_oppDiff`, `closed_twoElem_oppDiff_of_vanishesPair`, `apply_multiProd_threeElem*`, `closed_threeElem_case1`–`closed_threeElem_case6`, `multiProd_threeElem_eq_zero_case6` |
| Sections 5.3–5.4: multi-element block closed products (single and multiple differentials) | `MultiClosed.lean` | `apply_multiProd_singleDiff_blocks`, `closed_singleDiff_blocks_case1`–`closed_singleDiff_blocks_case3`, `pow_apply_multiProd_eq_zero_of_sum_pred_lt`, `closed_multiDiff_blocks_of_sum_bound`, `closed_multiDiff_blocks_of_deriv_eq_zero`, `closed_multiDiff_blocks_of_match_or_vanish` |
| Sections 4.3 & 5.1: characteristic-zero sharpness counterexamples for statement discrepancies | `Counterexamples.lean` | `exists_counterexample_block_self_pair_card_one`, `exists_counterexample_paired_block_order_ineq`, `exists_counterexample_twoElem_case3` |
| Sections 5.3 & 5.4: characteristic-zero sharpness counterexamples for multi-block discrepancies | `BlockCounterexamples.lean` | `exists_counterexample_singleDiff_blocks_case2`, `exists_counterexample_multiDiff_cond1`, `exists_counterexample_multiDiff_cond2` |
| Section 6: differential/orthogonality conditions `\eqref{groby}`, `\eqref{mordo}`, word normalization, homogeneous differential ideals, descended derivations | `DiffIdeals.lean` | `DiffCondition`, `DiffWord.orderIn`, `evalDiffWord_normalize_*`, `evalDiffWord_eq_zero_of_hasMaxDiffOrder`, `diffClosure`, `diffTwoSidedIdeal`, `isHomogeneous_asIdeal_diffTwoSidedIdeal`, `derivQuotient`, `quotientDiff`, `isHomogeneousDiff_quotientDiff` |
| Section 6: Lemma 1, quotient reductions, and submonoid grading restrictions | `DiffQuotient.lean` | `commRelSet`, `condRelSet`, `orthRelSet`, `maxOrdRelSet`, `maxPowRelSet`, `diffAlgebraRelSet`, `isHomogeneous_diffAlgebraIdeal`, `diffAlgebraQuotientGrading`, `multiGradedDiffAlgebra_of_conditions`, `liftDiffQuotient`, `diffQuotientReduction`, `gradedRestrictionSubalgebra`, `restrictGradedSubalgebraDeriv`, `nonnegUpperSubmonoid` |
| Non-vacuity and separation witnesses on concrete noncommutative and multi-graded infinite-dimensional algebras (Section 2 carriers & Section 6 Lemma 1) | `Witnesses.lean` | `mapMatrixDeriv`, `hasDistributedMaxPower_of_central_pow_eq_zero`, `MatrixPoly2`, `matrixPoly2_maxDiffOrder_and_distributedPower_separation`, `MatrixTruncPoly2`, `matrixTruncPoly2_witness`, `Poly3`, `poly3GradedAlgebra`, `poly3_lemma1_nontrivial_witness` |
| Joint intended-domain non-vacuity witness for Section 2 Theorem 1 & its closed-product Corollary | `HierarchyWitness.lean` | `hierarchy_and_corollary_nontrivial_witness` |

## Verification

Build and verify the formalization from the repository root with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2405_16271'
lake exe axioms --module 'Papers.arxiv_2405_16271'
```
