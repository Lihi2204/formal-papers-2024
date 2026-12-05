# $\mathbb{F}_q$-Primitive Points on Varieties over Finite Fields (`arXiv:2410.03836v1`)

## Source & Attribution

- **Title**: *$\mathbb{F}_q$-primitive points on varieties over finite fields*
- **Author(s)**: Soniya Takshak, Giorgos Kapetanakis, Rajendra Kumar Sharma
- **Copyright**: Copyright © 2024 Soniya Takshak, Giorgos Kapetanakis, Rajendra Kumar Sharma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.03836 (`arXiv:2410.03836v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical theorems of `arXiv:2410.03836v1` inside
`namespace Papers.arxiv_2410_03836` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), without custom axioms or `sorry`. Conjecture 4.3 (`UnitSpherePrimitivePointConjecture`)
remains open and is formalized as a `Prop` predicate assumed explicitly in the conditional corollary
`unitSphere_mem_mathfrakB_of_conjecture`. For Remark 4.2 on the unit sphere $z^2 = 1 - x^2 - y^2$,
the Lean formalization proves the asymptotic odd-$q$ thresholds ($q > 4.072 \times 10^9$ and
$q \equiv 3 \pmod 4$ with $q > 9.026 \times 10^8$), non-existence for $q \in \{3, 4, 5, 9, 13, 25\}$,
and explicit primitive witnesses for $q \in \{2, 7, 11, 17, 19, 23, 29, 31\}$;
the external GAP computer search reported in Remark 4.2 across the remaining intermediate finite
fields ($31 < q \le 4.072 \times 10^9$ for $q \equiv 1 \pmod 4$, $31 < q \le 9.026 \times 10^8$
for $q \equiv 3 \pmod 4$, and even prime powers $q = 2^k$ with $k \ge 3$) is outside the Lean formalization.

For a prime power $q$, a positive divisor $r \mid q - 1$, and a rational function
$f(x, y) \in \mathbb{F}_q(x, y)$ of degree sum $d$ that is not *primarily exceptional*
($f \in \Delta_q(d)$), the paper establishes asymptotic and explicit sufficient conditions
guaranteeing the existence of an $\mathbb{F}_q$-primitive point $(\alpha, \beta, \gamma)$ on the
surface $z^r = f(x, y)$ (meaning $\alpha, \beta, \gamma \in \mathbb{F}_q^*$ are primitive
elements, i.e., $f(\alpha, \beta)$ is $r$-primitive), and applies these results to the unit
sphere $z^2 = 1 - x^2 - y^2$.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `UnitSpherePrimitivePointConjecture` (Conjecture 4.3, explicit `Prop` hypothesis in `unitSphere_mem_mathfrakB_of_conjecture`).

## Module Map & Paper Correspondence

| Lean Module | Paper Section / Result | Main Declarations |
|---|---|---|
| [`Basic.lean`](Papers/arxiv_2410_03836/Basic.lean) | §2 (lines 133–155): coprime part $a_{(b)}$, squarefree divisor count $W(\ell)$, $r$-primitive, $e$-free, $(R, r)$-free, character indicator functions $\rho_e$ and $\mathbb{I}_{R, r}$ | `partCoprime`, `squarefreeDivisorCount`, `IsPrimitive`, `IsRPrimitive`, `IsEFree`, `IsRFFree`, `eFreeCharFun`, `rfFreeCharFun` |
| [`DivisorSum.lean`](Papers/arxiv_2410_03836/DivisorSum.lean) | §2 Lemma 2.1 (lines 158–161) & §4 Lemma 4.1 (lines 249–252) | `sum_abs_moebius_div_totient_mul_totient`, `constK64`, `squarefreeDivisorCount_le_const_mul_rpow` |
| [`Exceptional.lean`](Papers/arxiv_2410_03836/Exceptional.lean) | §3 Definition 3.1 (lines 171–186): exceptional & primarily exceptional rational functions, $\Delta_q(d)$, counting function $N_f(\ell, R)$, set $\mathfrak{B}_f$ | `IsExceptionalRatFunc`, `IsPrimarilyExceptional`, `DeltaSet`, `tripleCount`, `IsPrimitiveSurfacePoint`, `mathfrakB` |
| [`CharacterIndicators.lean`](Papers/arxiv_2410_03836/CharacterIndicators.lean) | §2 (lines 141–155): orthogonality proofs that $\rho_e$ and $\mathbb{I}_{R, r}$ are $\{0, 1\}$-valued characteristic functions | `eFreeCharFun_eq_indicator`, `rfFreeCharFun_eq_indicator` |
| [`AdjoinRootNorm.lean`](Papers/arxiv_2410_03836/AdjoinRootNorm.lean) | §2 helper algebra for norm-degree and resultant bounds on cyclic extensions | `norm_adjoinRoot_mk_comm`, `norm_adjoinRoot_mk_X_sub_C` |
| [`StepanovBound.lean`](Papers/arxiv_2410_03836/StepanovBound.lean) | §2 Lemma 2.2 (lines 165–168, Cochrane–Pinner / Weil–Stepanov rational-function character sum bound) | `norm_sum_mulChar_ratFunc_le`, `norm_sum_mulChar_div_poly_le` |
| [`PairCharacterBound.lean`](Papers/arxiv_2410_03836/PairCharacterBound.lean) | §3 (lines 203–216): single-character-pair bound $\|\mathcal{S}_{d_1, d_2}\| \le d \phi(q - 1) q^{1/2}$ | `norm_sum_extMulChar_pair_le` |
| [`CharacterSumBound.lean`](Papers/arxiv_2410_03836/CharacterSumBound.lean) | §3 (lines 194–221): `NoPrimMonomialPowerFactor`, expansion of $N_f(\ell, R)$, boundary pole estimate, lower bound on $\mathrm{Re} \sum \mathcal{S}_{d_1, d_2}$ | `NoPrimMonomialPowerFactor`, `tripleCount_eq_sum_card_nonZeroBivarSet`, `charSumOnDenom_re_lower_bound` |
| [`MainTheorems.lean`](Papers/arxiv_2410_03836/MainTheorems.lean) | §3 Theorem 3.2 (lines 187–224) & Corollary 3.3 (lines 227–229) | `tripleCount_pos_of_bound`, `sufficient_condition`, `mem_mathfrakB_of_gt_threshold`, `exists_threshold_C` |
| [`SieveBase.lean`](Papers/arxiv_2410_03836/SieveBase.lean) | §3 Theorem 3.5 (lines 237–244): base Cohen–Huczynska sieve inequality & character-sum helpers | `sum_nonZeroBivarSet_indicator_re`, `sieve_tripleCount_lower_bound`, `extMulChar_sum_denomNonZero_norm_le` |
| [`SieveDiff1.lean`](Papers/arxiv_2410_03836/SieveDiff1.lean) | §3 Theorem 3.5 (lines 237–244): first prime-extension sieve difference bound | `sieve_diff1_re_lower_bound` |
| [`SieveDiff2.lean`](Papers/arxiv_2410_03836/SieveDiff2.lean) | §3 Theorem 3.5 (lines 237–244): second prime-extension sieve difference bound | `sieve_diff2_re_lower_bound` |
| [`CohenHuczynskaSieve.lean`](Papers/arxiv_2410_03836/CohenHuczynskaSieve.lean) | §3 Theorem 3.5 (lines 238–244): Cohen–Huczynska sieving improvement | `improved_sieve` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2410_03836/ErrataCounterexamples.lean) | §3 formalization-notes verification: explicit counterexamples over $\mathbb{F}_{269}$, $\mathbb{F}_{2309}$, $\mathbb{F}_2$, and general primes $p$ | `counterexample269_not_mem_mathfrakB`, `counterexample2309_not_mem_mathfrakB`, `counterexample2_not_mem_mathfrakB`, `sufficient_condition_without_monomial_hyp_false`, `sufficient_condition_at_card_two_false`, `improved_sieve_without_monomial_hyp_false`, `improved_sieve_at_card_two_false`, `corollary_3_3_without_monomial_hyp_false` |
| [`ExplicitThresholds.lean`](Papers/arxiv_2410_03836/ExplicitThresholds.lean) | §4 (lines 254–267): general explicit threshold $C_{d, r} \le 7.65712 \times 10^{18} (rd)^6$ and $C_{2, 2}$ bounds for $q \equiv 1, 3 \pmod 4$ | `mem_mathfrakB_of_gt_explicit_C`, `mem_mathfrakB_of_r2_d2_mod4_eq1`, `mem_mathfrakB_of_r2_d2_mod4_eq3` |
| [`UnitSphere.lean`](Papers/arxiv_2410_03836/UnitSphere.lean) | §3 Remark 3.4 ($r = 1$ primitive triples and $n$-variable tuples) & §4 Remark 4.2 / Conjecture 4.3 (unit sphere $z^2 = 1 - x^2 - y^2$), plus non-vacuity witnesses | `exists_primitive_triple_of_sufficient_condition`, `exists_primitive_triple_of_mem_DeltaSet`, `exists_primitive_tuple_of_sufficient_condition`, `exists_primitive_tuple_of_not_primarilyExceptional`, `unitSphereRatFunc_mem_DeltaSet`, `unitSphereRatFunc_noPrimMonomialPowerFactor`, `unitSphere_mem_mathfrakB_of_gt`, `unitSphere_mem_mathfrakB_of_gt_mod4_eq3`, `unitSphere_no_primitive_point_q3`..`q25`, `unitSphere_exists_primitive_point_q2`..`q31`, `UnitSpherePrimitivePointConjecture`, `unitSphere_mem_mathfrakB_of_conjecture`, `sufficient_condition_nonvacuous`, `improved_sieve_nonvacuous`, `unitSphere_mem_mathfrakB_of_gt_nonvacuous` |

## Formalization Notes

1. **Monomial-power hypothesis (`NoPrimMonomialPowerFactor`) in Theorem 3.2, Corollary 3.3, Remark 3.4, and Theorem 3.5 (`main.tex`, `arXiv:2410.03836v1`, lines 187–244)**:
   In the proof of Theorem 3.2 (`main.tex:213-216`), comparing multiplicities of irreducible factors $f_j(y)$ in $y^{n_1} f(\alpha^k, y)^{n_2} = c G(y)^{q-1}$ leaves open the case where $f(\alpha^k, y) = \omega y^t g(y)^s$ with $s \mid q - 1$, $s > 1$, and $t \not\equiv 0 \pmod s$. Such functions belong to $\Delta_q(d)$ yet satisfy $y^{n_1} f(\alpha^k, y)^{n_2} = c G(y)^{q-1}$ for $n_2 = (q-1)/s$ and $n_1 + t n_2 \equiv 0 \pmod{q-1}$. Formally verified counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2410_03836/ErrataCounterexamples.lean) show that without ruling out this monomial-power case, Theorem 3.2, Theorem 3.5, and Corollary 3.3 do not hold as stated:
   - Over $\mathbb{F}_{269}$ ($r = 1, d = 1$, $f(x, y) = 2/y \in \Delta_{269}(1)$): `counterexample269_ineq` verifies $16 < \sqrt{269}$, yet `counterexample269_not_mem_mathfrakB` proves $269 \notin \mathfrak{B}_{2/y}$ (`sufficient_condition_without_monomial_hyp_false`, `improved_sieve_without_monomial_hyp_false`).
   - Over $\mathbb{F}_{2309}$ ($r = 1, d = 3$, $f(x, y) = 2y(y+1)^2 \in \Delta_{2309}(3)$): `counterexample2309_ineq` verifies $48 < \sqrt{2309}$, yet `counterexample2309_not_mem_mathfrakB` proves $2309 \notin \mathfrak{B}_f$.
   - Over arbitrarily large primes $p$: `corollary_3_3_without_monomial_hyp_false` refutes Corollary 3.3 (`main.tex:227-229`) without `NoPrimMonomialPowerFactor` by exhibiting $f(x, y) = c/y \in \Delta_p(1)$ with $c \in \mathbb{F}_p^*$ primitive (hence non-square), for which $p \notin \mathfrak{B}_1(f)$.
   Adding `NoPrimMonomialPowerFactor f` (`CharacterSumBound.lean`) repairs Theorem 3.2, Corollary 3.3, Remark 3.4, and Theorem 3.5, and holds automatically for the unit sphere $1 - x^2 - y^2$ over every odd finite field with $q > 3$ (`unitSphereRatFunc_noPrimMonomialPowerFactor`).
2. **Cardinality hypothesis $q > 2$ (`main.tex:187-192`, `232-234`, `238-244`)**:
   Over $\mathbb{F}_2$, $q - 1 = 1$ has no divisor $s > 1$, so neither `DeltaSet` nor `NoPrimMonomialPowerFactor` excludes $f(x, y) = x + y \in \Delta_2(1)$. For $(r, d) = (1, 1)$, $1 < \sqrt{2}$ holds (`counterexample2_ineq`), yet $(1, 1)$ is the sole primitive pair over $\mathbb{F}_2$ and $1 + 1 = 0 \notin \mathbb{F}_2^*$, so $2 \notin \mathfrak{B}_{x+y}$ (`counterexample2_not_mem_mathfrakB`, `sufficient_condition_at_card_two_false`, `improved_sieve_at_card_two_false`). Adding `2 < Fintype.card F` repairs Theorem 3.2, Remark 3.4, and Theorem 3.5, and follows automatically from the threshold bounds in Corollary 3.3 and Section 4.
3. **Remark 3.4 tuple notation (`main.tex:232-234`)**:
   The text prints $(\alpha_1, \alpha_2, \dots, \alpha_{n-1}, f(\alpha_1, \alpha_2, \dots, \alpha_n))$ with $\alpha_n$ omitted before $f(\alpha_1, \dots, \alpha_n)$; [`UnitSphere.lean`](Papers/arxiv_2410_03836/UnitSphere.lean) formalizes the full $(n+1)$-tuple $(\alpha_0, \dots, \alpha_m, f(\alpha_0, \dots, \alpha_m))$ in `exists_primitive_tuple_of_sufficient_condition` and `exists_primitive_tuple_of_not_primarilyExceptional`.
4. **Remark 4.2 finite-field checks & Conjecture 4.3 (`main.tex:268-276`)**:
   Remark 4.2 lists $q = 3, 5, 9, 13, 25$ as the prime powers without an $\mathbb{F}_q$-primitive point on $x^2 + y^2 + z^2 = 1$; `unitSphere_no_primitive_point_q4` formally verifies that $q = 4$ is also an exception (over $\mathbb{F}_4$, every primitive element satisfies $x^2 + x + 1 = 0$, forcing $(\alpha + \beta + \gamma)^2 = 1$ to contradict $\alpha^2 + \beta^2 + \gamma^2 + \alpha + \beta + \gamma + 3 = 0$), while `unitSphere_exists_primitive_point_q2` verifies $(1, 1, 1)$ over $\mathbb{F}_2$. Conjecture 4.3 (`q > 25`) is unaffected by $q = 4$ and is formalized as the `Prop` definition `UnitSpherePrimitivePointConjecture` (`unitSphere_mem_mathfrakB_of_conjecture`). The intermediate GAP search range ($31 < q \le 4.072 \times 10^9$ for $q \equiv 1 \pmod 4$, $31 < q \le 9.026 \times 10^8$ for $q \equiv 3 \pmod 4$, and even $q = 2^k$ with $k \ge 3$) is outside the Lean formalization.
