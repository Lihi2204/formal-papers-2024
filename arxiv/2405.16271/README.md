# The hierarchies of identities and closed products for multiple complexes

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in Daniel Levin and Alexander Zuevsky,
*The hierarchies of identities and closed products for multiple complexes*.

## Formalization Notes

All citations below refer to the compiled LaTeX source
`identZ.tex` of Daniel Levin and Alexander Zuevsky,
*The hierarchies of identities and closed products for multiple complexes*
(`arXiv:2405.16271`, dated 2026-03-05 in `SOURCE_LICENSE.txt`; version number not recorded in
`SOURCE_LICENSE.txt`).

### 1. Section 3.1 (`identZ.tex`, lines 2205–2207): implicit `2`-torsion-freeness when inferring $d_a\phi, d_a\psi \in \mathcal{I}(2)$

- **Compiled statement**: From $(\phi, \psi) \in \mathcal{I}(2)$ and Eq. (3.2) (`identZ.tex`, lines 2191–2201) at $a = b$, lines 2205–2207 conclude $d_a\phi, d_a\psi \in \mathcal{I}(2)$.
- **Note**: Setting $a = b$ in Eq. (3.2) yields $x = -x$, i.e., $2x = 0$, for every multiple product $x$ containing $d_a\phi$ and $d_a\psi$ at distinct positions. Dividing by $2$ holds automatically over $\mathbb{C}$ (used in Eq. (2.5), `identZ.tex`, line 1576) or any base ring in which $2$ is a unit, but fails over arbitrary rings of characteristic $2$.
- **Counterexample**: `Papers.arxiv_2405_16271.exists_counterexample_vanishesPair_deriv_charTwo` in `Counterexamples.lean` constructs the commutative $\mathbb{Z}/2\mathbb{Z}$-algebra $\mathbb{F}_2[x_0, x_1, x_2, x_3] / (x_0^2, x_0 x_1, x_1^2, x_2^2, x_3^2, x_0 x_2, x_1 x_3, x_0 x_3 + x_1 x_2)$ with derivation $D = x_2 \partial_0 + x_3 \partial_1$ satisfying $D^2 = 0$, $(x_0, x_1) \in \mathcal{I}(2)$, and distributed maximal power $2$ on $x_0, x_1, D x_0, D x_1$, yet $D x_0 \cdot D x_1 = x_2 x_3 \neq 0$, so $(D x_0, D x_1) \notin \mathcal{I}(2)$.
- **Formalized statements**: `Papers.arxiv_2405_16271.two_nsmul_multiProd_eq_zero_of_vanishesPair_deriv` (`Identities.lean`) proves `2 • multiProd R l f = 0` unconditionally over any `[CommRing R] [Ring A] [Algebra R A]`, `vanishesPair_deriv` proves `VanishesPair R (D φ) (D ψ)` under `2`-torsion-freeness (`∀ x : A, 2 • x = 0 → x = 0`), `isDistributedIdeal_deriv_pair` proves `IsDistributedIdeal R 2 {D φ, D ψ}` under `2`-torsion-freeness, and `vanishesPair_deriv_of_isUnit_two` specializes to `IsUnit (2 : R)`.

### 2. Section 3.6 (`identZ.tex`, lines 2683–2698): $\mathbb{Z}$-graded cutoff model for total maximal differential order

- **Compiled statement**: For $\sum_{i=1}^t p_i(\phi_i) = p$ with $p_i(\phi_i) < p(\phi_i)$, lines 2683–2698 write $\times d_a^{p_i(\phi_i)} \phi_i \in \mathcal{I}(p)$ and conclude that the product vanishes.
- **Note**: A product of $t$ factors whose differential orders sum to $p$ can have fewer than $p$ slots ($t < p$), so an order-$p$ distributed ideal $\mathcal{I}(p)$ does not directly govern a $t$-slot product without an ambient grading cutoff.
- **Formalized statement**: `Papers.arxiv_2405_16271.multiProd_eq_zero_of_totalMaxOrder` (`Identities.lean`) models this vanishing via a $\mathbb{Z}$-graded algebra cutoff ($\mathcal{A}_k = \bot$ for $k \ge p$) with a homogeneous degree-$1$ derivation and nonnegative base degrees, alongside `multiProd_eq_zero_of_totalMaxPower` for the distributed-ideal case.

### 3. Section 4.3, Case 1, Condition 2 (`identZ.tex`, lines 2998–3037): missing multiplicity condition $q_s \ge 2$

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

### 4. Section 4.3, Case 2, Condition 2 (`identZ.tex`, lines 3052–3102): order inequality $2p_i \ge p(\phi)$ does not substitute for a maximal-power bound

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

### 5. Section 5.1, Case 3 (`identZ.tex`, lines 3264–3286): missing global operator relation $d_a \circ d_{\bar a} = 0$

- **Compiled statement**: Assuming $d_a\phi, \psi \in \mathcal{I}(2)$ and the pointwise equalities
  $d_a d_{\bar a}\phi = d_{\bar a} d_a\phi = 0$, lines 3270–3286 assert that
  $d_a(\ldots, d_{\bar a}\phi, \ldots, \psi, \ldots) = 0$ by rewriting the second Leibniz term as
  $(\ldots, d_a\phi, \ldots, d_{\bar a}\psi, \ldots)$ and applying Eq. (3.1).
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

### 6. Section 5.3, Case 2 (`identZ.tex`, lines 3334–3379): missing distinct-block or multiplicity $q_j \ge 2$ condition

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

### 7. Section 5.4, Conditions 1 and 2 (`identZ.tex`, lines 3461–3493): existential block quantification vs. universal / sum-bound conditions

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
- **Source**: https://arxiv.org/abs/2405.16271 (`arXiv:2405.16271v4`, `identZ.tex`, dated 2026-03-05 in `SOURCE_LICENSE.txt`; version number not recorded in `SOURCE_LICENSE.txt`); arXiv math.FA (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All compiled formalizable definitions, Theorem 1
  and its closed-product Corollary (Section 2), all identity families in Sections 3.1–3.6, all single-element closed-product families in Sections 4.1–4.4, all
  multi-element closed-product families in Sections 5.1–5.4, and Lemma 1 with its differential quotient and grading-restriction constructions in
  Section 6 are formalized inside `namespace Papers.arxiv_2405_16271`.
  Statement discrepancies and implicit assumptions in Sections 3.1, 3.6, 4.3, 5.1, 5.3, and 5.4 are repaired with sharp hypotheses and accompanied by compiling counterexamples (`ZMod 2` in Section 3.1 and `ℚ`-algebras in Sections 4.3, 5.1, 5.3, 5.4) in `Counterexamples.lean` and `BlockCounterexamples.lean`; see `## Formalization Notes`.
- **Canonical carriers**: Derivations are modeled by `TauCeti.derivationLieAlgebra R A` (and
  descended to quotients via `TauCeti.derivationQuotientHom` and
  `TauCeti.stableDerivations`), associative `l`-ary multilinear products by
  `MultilinearMap.mkPiAlgebraFin R l A`, internal multi-gradings by `GradedAlgebra` /
  `SetLike.GradedMonoid` and `TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece`, and defining
  ideals by `TwoSidedIdeal`.

## Section-to-Module Map

| Source section (`identZ.tex`) | Lean module (`Papers/arxiv_2405_16271/`) | Main declarations |
|:--- |:--- |:--- |
| Section 2: multi-indices, `l`-ary product, Leibniz rule (Eq. (2.2)), commutation relations (Eq. (2.5)), ideals `\mathcal{I}(q)`, completions, maximal orders & words (Eq. (2.6), Eq. (2.7)) | `Defs.lean` | `MultiIndex`, `shiftIndex`, `multiProd`, `deriv_map_multiProd`, `IsHomogeneousDiff`, `DiffDir`, `SatisfiesCommRel`, `IsZeroProduct`, `IsDistributedIdeal`, `VanishesWhenDistributed`, `VanishesPair`, `HasDistributedMaxPower`, `IsClosedCompletion`, `HasMaxDiffOrder`, `DiffWord`, `evalDiffWord`, `IsAdmissibleWord` |
| Section 2: slot-distributed word actions and commutation normal forms | `WordActions.lean` | `dirSeqToWord`, `consDir`, `applyWordTuple`, `slotWords`, `slotDirSeq`, `iterated_deriv_comm_of_satisfiesCommRel`, `evalDiffWord_eq_smul_normalForm` |
| Section 2: Theorem 1 (Eq. (2.9), Eq. (2.8)) and Corollary 1 | `Hierarchy.lean` | `IsClosedProd`, `evalDiffWord_dirSeqToWord_multiProd`, `iterated_deriv_multiProd_eq_sum`, `IsSubMaxPower`, `IsAdmissibleAssignment`, `first_hierarchy_identity`, `hierarchy_identity_of_closedCompletion`, `hierarchy_identity_of_vanishesOnSlots`, `hierarchy_step_of_sum_eq_zero`, `iterated_deriv_multiProd_eq_zero_of_sum_maxOrd_lt`, `isClosedProd_of_deriv_eq_hierarchy`, `isClosedProd_of_sum_deriv_eq_zero`, `isClosedProd_multiProd_of_update_eq_zero` |
| Section 3 (Sections 3.1–3.6): Eq. (3.1), Eq. (3.2), Eq. (3.3), Eq. (3.4), Eq. (3.5), Eq. (3.6), Eq. (3.7) | `Identities.lean` | `transfer_deriv_of_vanishesPair`, `transfer_two_deriv_of_vanishesPair`, `two_nsmul_multiProd_eq_zero_of_vanishesPair_deriv`, `vanishesPair_deriv`, `vanishesPair_deriv_of_isUnit_two`, `isDistributedIdeal_deriv_pair`, `iterated_deriv_of_vanishesPair`, `two_elements_single_deriv_*`, `second_identity_of_maxPower`, `iterated_identity_of_maxPower*`, `single_element_higher_order_identity`, `multi_element_single_deriv_identity`, `general_poly_identity`, `general_poly_second_deriv_identity`, `multiProd_eq_zero_of_totalMaxPower`, `multiProd_eq_zero_of_totalMaxOrder` |
| Section 4 (Sections 4.1–4.4): single-element closed products, Eq. (4.4), paired block iterates, two-differential single-element cases, commutative power rules | `SingleClosed.lean` | `apply_multiProd_const_slots`, `apply_multiProd_eq_zero_of_const_slots`, `apply_multiProd_eq_zero_of_diff_slots`, `apply_multiProd_eq_zero_of_diff_and_base_slots`, `apply_multiProd_eq_zero_of_iterate_slots*`, `apply_multiProd_eq_zero_of_iterate_and_base_slots`, `apply_multiProd_eq_zero_of_block_*`, `apply_multiProd_eq_zero_of_block_other_vanishes`, `apply_multiProd_eq_zero_of_paired_block_*`, `apply_multiProd_eq_zero_of_opp_*`, `map_pow_comm`, `map_iterate_pow_comm`, `apply_multiProd_const_slots_comm` |
| Sections 5.1–5.2: two- and three-element closed products | `TwoAndThreeClosed.lean` | `multiProd_swap_deriv_of_isZeroProduct`, `closed_twoElem_sameDiff`, `closed_twoElem_oppDiff_direct`, `closed_twoElem_oppDiff`, `closed_twoElem_oppDiff_of_vanishesPair`, `apply_multiProd_threeElem*`, `closed_threeElem_case1`–`closed_threeElem_case6`, `multiProd_threeElem_eq_zero_case6` |
| Sections 5.3–5.4: multi-element block closed products (single and multiple differentials) | `MultiClosed.lean` | `apply_multiProd_singleDiff_blocks`, `closed_singleDiff_blocks_case1`–`closed_singleDiff_blocks_case3`, `pow_apply_multiProd_eq_zero_of_sum_pred_lt`, `closed_multiDiff_blocks_of_sum_bound`, `closed_multiDiff_blocks_of_deriv_eq_zero`, `closed_multiDiff_blocks_of_match_or_vanish` |
| Sections 3.1, 4.3 & 5.1: characteristic-`2` and characteristic-zero sharpness counterexamples | `Counterexamples.lean` | `exists_counterexample_vanishesPair_deriv_charTwo`, `exists_counterexample_block_self_pair_card_one`, `exists_counterexample_paired_block_order_ineq`, `exists_counterexample_twoElem_case3` |
| Sections 5.3 & 5.4: characteristic-zero sharpness counterexamples for multi-block discrepancies | `BlockCounterexamples.lean` | `exists_counterexample_singleDiff_blocks_case2`, `exists_counterexample_multiDiff_cond1`, `exists_counterexample_multiDiff_cond2` |
| Section 6: differential/orthogonality conditions (Eq. (6.1), Eq. (6.2)), word normalization, homogeneous differential ideals, descended derivations | `DiffIdeals.lean` | `DiffCondition`, `DiffWord.orderIn`, `evalDiffWord_normalize_*`, `evalDiffWord_eq_zero_of_hasMaxDiffOrder`, `diffClosure`, `diffTwoSidedIdeal`, `isHomogeneous_asIdeal_diffTwoSidedIdeal`, `derivQuotient`, `quotientDiff`, `isHomogeneousDiff_quotientDiff` |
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
