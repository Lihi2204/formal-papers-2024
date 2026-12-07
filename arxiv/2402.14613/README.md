# Factorization and Irreducibility of Composed Products (`arXiv:2402.14613v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lukas Kölsch, Lucas Krompholz, and Gohar M. Kyureghyan,
*Factorization and irreducibility of composed products* (`arXiv:2402.14613v1`).

## Formalization Notes

The notes below record mathematical discrepancies observed in the compiled LaTeX source of Lukas Kölsch,
Lucas Krompholz, and Gohar M. Kyureghyan, *Factorization and irreducibility of composed products*
(`arXiv:2402.14613v1`, `conjugate-cancellation.tex`), together with
compiled counterexamples and the amended statements formalized in Lean 4.

### 1. Sign in the Orbit Divisibility Criterion (Lemma 2.2(ii))

- **Location**: `conjugate-cancellation.tex:195` (, `arXiv:2402.14613v1`).
- **Printed statement**: The elements $\alpha^{q^i} \diamond \beta^{q^j}$ and
  $\alpha^{q^u} \diamond \beta^{q^v}$ lie in the same Frobenius orbit if and only if
  $\gcd(m, n) \mid (u - i) + (v - j)$.
- **Note**: Existence of $t \in \mathbb{Z}$ satisfying $i + t \equiv u \pmod m$ and
  $j + t \equiv v \pmod n$ is equivalent by the Generalized Chinese Remainder Theorem to
  $\gcd(m, n) \mid (u - i) - (v - j)$, not $(u - i) + (v - j)$.
- **Counterexample**: At $q = 2$, $(m, n) = (3, 6)$, $(i, j) = (0, 0)$, and $(u, v) = (1, 1)$,
  the pairs lie in the same orbit ($t = 1$), yet $\gcd(3, 6) = 3 \nmid (1 - 0) + (1 - 0) = 2$
  (`Papers.arxiv_2402_14613.sameOrbit_add_counterexample` in `Orbits.lean`).
- **Amended formalization**: `Papers.arxiv_2402_14613.sameOrbit_iff` in `Orbits.lean` proves the
  criterion with $\gcd(m, n) \mid (u - i) - (v - j)$.

### 2. Typographical Polynomial Reference in Distinct-Factors Criterion (Corollary 2.13)

- **Location**: `conjugate-cancellation.tex:454` (, `arXiv:2402.14613v1`).
- **Printed statement**: "In particular, $m_{\alpha\diamond\beta^{q^i}}$ has $\gcd(m, n)$ distinct
  irreducible factors over $\mathbb{F}_q$ if and only if for every $i \ne i'$,
  $0 \le i, i' \le \gcd(m, n) - 1$ the elements $\alpha\diamond\beta^{q^i}$ and
  $\alpha\diamond\beta^{q^{i'}}$ are not conjugates over $\mathbb{F}_q$."
- **Note**: Because $m_{\alpha\diamond\beta^{q^i}}$ is a minimal polynomial over
  $\mathbb{F}_q$, it is itself irreducible and always has exactly $1$ monic irreducible factor
  (never $\gcd(m, n)$ when $\gcd(m, n) > 1$). The intended polynomial is $m_\alpha \diamond m_\beta$.
- **Witness**: `Papers.arxiv_2402_14613.minpoly_op_irreducible_and_unique_factor` in
  `Decomposition.lean` confirms that $m_{\alpha\diamond\beta^{q^i}}$ is irreducible with a unique
  monic irreducible factor.
- **Amended formalization**: `Papers.arxiv_2402_14613.composedProduct_minpoly_distinct_factors_tfae`
  and `Papers.arxiv_2402_14613.cor213_factorization` in `Decomposition.lean` state and prove the
  equivalence for $m_\alpha \diamond m_\beta$.

### 3. Positive-Degree Requirement in the Degree-Bound Criteria (Lemma 3.12 & Proposition 3.13)

- **Location**: `conjugate-cancellation.tex:754–757` (Lemma 3.12) and `764–767` (Proposition 3.13,
  , `arXiv:2402.14613v1`).
- **Printed statements**: Lemma 3.12 states that for $\psi \in \mathbb{F}_q[X]$ and
  $\alpha \in \mathcal{F}_q(m)$ with $\psi(\alpha) \in \mathcal{F}_q(d)$, one has
  $m \le d \cdot \deg(\psi)$; Proposition 3.13 requires a coefficient polynomial $\chi_i$ with
  $\deg(\chi_i) < n_1$ and a $\psi_j$ with $\deg(\psi_j) < m_1$ without excluding degree $0$.
- **Note**: If $\psi$ is a nonzero constant polynomial ($\deg(\psi) = 0$), then
  $\psi(\alpha) \in \mathbb{F}_q = \mathcal{F}_q(1)$ and $d \cdot \deg(\psi) = 0 < m$; similarly,
  allowing degree-$0$ coefficient polynomials in Proposition 3.13 permits bivariate polynomials that
  fail conjugate cancellation.
- **Counterexamples**:
  - `Papers.arxiv_2402_14613.munemasa_deg_zero_counterexample` in `BivariateCriteria.lean`
    exhibits $\psi = 1$ over $\mathbb{F}_2$ at $m = 2$, where $d = 1$ and $d \cdot \deg(\psi) = 0 < 2$.
  - `Papers.arxiv_2402_14613.simple_criterion_const_counterexample` in `BivariateCriteria.lean`
    exhibits $\phi(X, Y) = 1 + X^2 Y$ over $\mathbb{F}_3$ at $(m, n) = (4, 3)$ ($m_1 = 2$,
    $n_1 = 3$), which has $\chi_0(Y) = 1$ of degree $0 < n_1$ and $\psi_0(X) = 1$ of degree
    $0 < m_1$ yet fails conjugate cancellation on $\mathcal{F}_3(4) \times \mathcal{F}_3(3)$
    because $\alpha^9 = -\alpha$ gives $\phi(\alpha^9, \beta) = 1 + (-\alpha)^2 \beta =
    \phi(\alpha, \beta)$.
- **Amended formalization**: `Papers.arxiv_2402_14613.le_finrank_adjoin_aeval_mul_natDegree`
  and `Papers.arxiv_2402_14613.satisfiesConjugateCancellation_of_exists_natDegree_lt_minFac` in
  `BivariateCriteria.lean` include the required $0 < \deg$ hypotheses.

### 4. Lower Summation Index in the Staircase Polynomial (Definition 4.4 & Theorem 4.5)

- **Location**: `conjugate-cancellation.tex:892, 906` (Definition 4.4 and Theorem 4.5,
  , `arXiv:2402.14613v1`).
- **Printed definition**: $e = \sum_{k=1}^{mn-1} c_{k \bmod m, k \bmod n} X^k$, starting at $k = 1$
  and omitting the constant term $c_{0, 0} X^0$ (whereas the proof of Theorem 4.5 on lines 899–901
  sums from $k = 0$ to $mn - 1$).
- **Note**: Omitting the $k = 0$ term breaks Theorem 4.5.
- **Counterexample**: At $q = 2$, $(m, n) = (2, 3)$, and $\phi(X, Y) = XY$ ($c_{0, 0} = 1$ and
  $c_{i, j} = 0$ otherwise), for any $(\alpha, \beta) \in \mathcal{N}_2(2) \times \mathcal{N}_2(3)$
  the product $\phi(\alpha, \beta) = \alpha \beta$ is normal in $\mathbb{F}_{2^6}$, yet the
  $k \ge 1$ staircase sum vanishes identically and is not coprime to $X^6 - 1$
  (`Papers.arxiv_2402_14613.staircasePoly_from_one_counterexample` in `StaircaseNormal.lean`).
- **Amended formalization**: `Papers.arxiv_2402_14613.staircasePoly` sums over $0 \le k < mn$,
  for which `Papers.arxiv_2402_14613.phiOp_bilinearQPoly_mem_normalElements_iff` in
  `StaircaseNormal.lean` establishes Theorem 4.5.

### 5. Missing Nonzero Hypothesis in Small-Degree Linearized Criterion (Theorem 4.2)

- **Location**: `conjugate-cancellation.tex:846–852` (,
  `arXiv:2402.14613v1`).
- **Printed statement**: Let $m > 1$ and $m_1$ be the largest divisor of $m$ with $m_1 < m$, and
  let $\psi \in \mathbb{F}_q[X]$ be a $q$-polynomial with $\deg(\psi) < q^{m - m_1}$. Then
  $\psi(\alpha) \in \mathcal{F}_q(m)$ for all $\alpha \in \mathcal{N}_q(m)$.
- **Note**: The statement omits $\psi \neq 0$. The zero polynomial $\psi = 0$ is a
  $q$-polynomial with degree bound $< q^{m - m_1}$ (since $\deg(0) = -\infty$ and `natDegree 0 = 0`),
  yet $0(\alpha) = 0 \in \mathbb{F}_q = \mathcal{F}_q(1) \neq \mathcal{F}_q(m)$ for $m > 1$
  (and the proof's step $\deg(\psi) \ge q^{m - k}$ implicitly uses $\psi \neq 0$).
- **Counterexample**: At $q = 2$ and $m = 2$ ($m_1 = 1$), `ψ = 0` is `2`-linearized with
  `natDegree 0 = 0 < 2^(2 - 1) = 2`, yet `aeval α 0 = 0 ∉ primitiveElements (ZMod 2) _ 2` for a
  normal element `α` (`Papers.arxiv_2402_14613.linearized_zero_poly_counterexample` in
  `LinearizedCriteria.lean`).
- **Amended formalization**: `Papers.arxiv_2402_14613.aeval_mem_primitiveElements_of_isQLinearized`,
  `Papers.arxiv_2402_14613.aeval_mem_primitiveElements_of_isQLinearized_of_largest_proper_dvd`, and
  `Papers.arxiv_2402_14613.satisfiesConjugateCancellation_bilinearQPoly_of_exists_natDegree_lt` in
  `LinearizedCriteria.lean` include the required nonzero polynomial hypotheses.

## Source & Attribution

- **Title**: *Factorization and irreducibility of composed products*
- **Author(s)**: Lukas Kölsch, Lucas Krompholz, Gohar M. Kyureghyan
- **Copyright**: Copyright © 2024 Lukas Kölsch, Lucas Krompholz, Gohar M. Kyureghyan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.14613 (`arXiv:2402.14613v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, algorithms,
worked examples, and mathematical remarks in Sections 1–4 of `arXiv:2402.14613v1`
(`conjugate-cancellation.tex`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

Five minor discrepancies in `arXiv:2402.14613v1` (a sign in Lemma 2.2(ii), a typographical
polynomial reference in Corollary 2.13, the implicit positive-degree requirement in Lemma 3.12 and
Proposition 3.13, the lower summation index in Definition 4.4, and the nonzero polynomial requirement
in Theorem 4.2) are documented with compiled counterexamples and amended theorems in
`## Formalization Notes`.

## Shared Prerequisites in `PaperLib`

Two paper-independent prerequisites were formalized in `PaperLib`:

- `PaperLib.Data.Int.GeneralizedCRT`: Generalized Chinese Remainder Theorem for arbitrary
  moduli, diagonal coset orbit characterization, valuation-part decompositions
  (`Nat.eqValPart`, `Nat.gtValPart`, `Nat.ltValPart`) and LCM-preserving divisors, largest proper
  divisor bounds via `Nat.minFac`, and a 2-adic CRT divisibility bridge.
- `PaperLib.FieldTheory.Finite.CoprimeNormal`: base-change persistence of normal elements across
  coprime-degree finite field extensions, multiplicative closure of normal elements in coprime
  degrees, and the polynomial-coprimality criterion for normal elements.

## Module Map (`Papers/arxiv_2402_14613/`)

| Module | Paper Coverage | Key Declarations |
| --- | --- | --- |
| `Defs.lean` | §1–2, §4 setup | `primitiveElements`, `IsFrobeniusInvariant`, `subfieldSlice`, `primitiveSlice`, `normalElements` |
| `ComposedProduct.lean` | §1–2 setup | `IsDiamondProduct`, `composedProductOver`, `composedProduct`, `map_composedProduct`, `map_composedProduct_minpoly` |
| `Orbits.lean` | Def. 1.1, Thm. 2.1, Lem. 2.2, Def. 2.3, Ex. 2.4 | `frobZPow`, `generalizedCRT_iff`, `sameOrbit_iff`, `sameOrbit_add_counterexample`, `SatisfiesOrigConjugateCancellation`, `SatisfiesConjugateCancellation`, `SatisfiesConjugateCancellationFor`, `SatisfiesWeakCancellation`, `example_cc_not_weak_setup` |
| `Factorization.lean` | §2.1–2.2: Mills, Thm. 2.5, Cor. 2.6, Thm. 2.7 | `irreducible_dvd_composedProduct_minpoly_iff`, `satisfiesConjugateCancellationFor_iff_exists_primitiveElements_lcm`, `satisfiesConjugateCancellationFor_iff_adjoin_eq`, `satisfiesConjugateCancellationFor_iff_mem_primitiveElements_mul`, `general_brawley_carlitz_tfae` |
| `ExtensionFactorization.lean` | §2.2: Lem. 2.8, Thm. 2.9, Cor. 2.10 | `frobCoeffMap`, `minpoly_frobeniusPow_factorization`, `irreducible_iff_exists_frobenius_factorization`, `composedProduct_map_frobeniusPow_mul_eq_prod`, `satisfiesConjugateCancellation_roots_iff_frobeniusPow_mul_irreducible`, `cor210_frobeniusPow_factorization` |
| `Decomposition.lean` | §2.3: Eq. (2.8), Lem. 2.11, Thm. 2.12, Cor. 2.13 | `composedProduct_minpoly_eq_prod`, `valPart_factorization_and_coprime`, `lcm_preserving_divisor_iff`, `brawley_carlitz_gcd_tfae`, `cor213_factorization`, `composedProduct_minpoly_distinct_factors_tfae`, `minpoly_op_irreducible_and_unique_factor` |
| `PhiCore.lean` | §3.1: Lem. 3.1, Lem. 3.2, Rmk. 3.3(ii) | `phiOp`, `bivariateTensorSum`, `phiOp_frobZPow_left_eq_iff`, `forall_phiOp_frobZPow_left_imp_iff`, `injOn_phiOp_conjugates_left`, `adjoin_range_eq_frobeniusPow_iff_forall_prime_dvd` |
| `BivariateCriteria.lean` | §3.2 & §3.4: Thm. 3.4, Rmk. 3.5, Thm. 3.6, Prop. 3.11, Lem. 3.12, Prop. 3.13, Ex. 3.14, Rmk. 3.15 | `satisfiesConjugateCancellation_bivariateTensorSum_iff`, `satisfiesConjugateCancellationFor_coeff_polys_iff`, `exists_phi_composedProduct_eq`, `satisfiesConjugateCancellation_of_max_div_minFac_lt_rank`, `le_finrank_adjoin_aeval_mul_natDegree`, `satisfiesConjugateCancellation_of_exists_natDegree_lt_minFac`, `munemasa_deg_zero_counterexample`, `simple_criterion_const_counterexample`, `example_xy_y_add_one_cc`, `orderOf_phiOp_rank_one_lt` |
| `Algorithmic.lean` | §3.3: Alg. 1, Prop. 3.8, Alg. 2 | `hornerEval`, `sqMulPow`, `verifyFieldExtension`, `verifyFieldExtension_eq_true_iff`, `verifyPrecomputeCost_le`, `verifyLoopCost_le`, `card_degreeLT_le_two_mul_primitive`, `avg_verifyLoopIterations_le_two`, `acceptsBivariateMatrix`, `acceptsBivariateMatrix_eq_true_iff`, `irreducible_composedProduct_of_acceptsBivariateMatrix`, `prob_acceptsBivariateMatrix_ge_one_fourth` |
| `PetrBerlekamp.lean` | §3.3: Prop. 3.9, Ex. 3.10 | `powerBasisOfPrimitive`, `petrBerlekampMatrix`, `petrBerlekampMatrix_pow_sub_one_mul_eq_zero_iff`, `satisfiesConjugateCancellationFor_iff_petrBerlekamp`, `example310_phi_cc_and_irreducible`, `example310_zeta_not_cc_and_not_irreducible` |
| `LinearizedCriteria.lean` | §4.1: Thm. 4.1, cyclic-shift test, Thm. 4.2 | `bilinearQPoly`, `bilinear_conjugateCancellation_normalElements_tfae`, `cyclicShiftMatrix`, `satisfiesConjugateCancellation_bilinearQPoly_iff_cyclicShiftMatrix`, `aeval_mem_primitiveElements_of_isQLinearized`, `satisfiesConjugateCancellation_bilinearQPoly_of_exists_natDegree_lt`, `linearized_zero_poly_counterexample` |
| `StaircaseNormal.lean` | §4.2: Prop. 4.3, Def. 4.4, Thm. 4.5, Thm. 4.6, Prop. 4.7 | `mul_mem_normalElements_of_coprime`, `add_add_const_notMem_normalElements`, `staircasePoly`, `phiOp_bilinearQPoly_mem_normalElements_iff`, `staircasePoly_from_one_counterexample`, `albert_add_mem_normalElements_iff`, `albert_sub_notMem_normalElements` |
| `Papers/arxiv_2402_14613.lean` | Top-level export | Re-exports all 12 modules above |
