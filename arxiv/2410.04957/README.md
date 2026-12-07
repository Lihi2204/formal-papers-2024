# Primitive Divisors of Lucas Sequences in Polynomial Rings

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Joaquim Cera Da Conceição,
> *Primitive Divisors of Lucas Sequences in Polynomial Rings*,
> `arXiv:2410.04957` (2025-03-13),
> <https://arxiv.org/abs/2410.04957>
> (staged LaTeX source in `main.tex`).

## Formalization Notes

This document records compiled-source statement discrepancies and proof-step/notation notes
identified while formalizing Joaquim Cera Da Conceição, *Primitive Divisors of Lucas Sequences
in Polynomial Rings* (`arXiv:2410.04957`, dated 2025-03-13; staged at
`main.tex`).

### 1. Section 2.2, Theorem 3 (`main.tex`, lines 339–344)

- **Source statement**: Assumes $R$ is a polynomial ring (in Section 2.2, a UFD $R = A[T]$) of
  characteristic $p = 0$, $U$ is a regular Lucas sequence, $\mathfrak{p}$ is an irreducible element
  of $R$, and $\rho := \rho_U(\mathfrak{p})$ exists, and concludes
  $v_\mathfrak{p}(U_{\rho n}) = v_\mathfrak{p}(U_\rho)$ for all $n \geq 1$.
- **Note**: In the preceding paragraph (line 339), the paper writes: *"In particular, any
  irreducible element $\mathfrak{p}$ is an irreducible polynomial with positive degree."* While
  every irreducible element of $K[T]$ over a field $K$ has positive degree, in $A[T]$ over a
  general UFD $A$ that is not a field (such as $A = \mathbb{Z}$ or $\mathbb{Z}[Y_1, \dots]$), a
  prime $c \in A$ remains an irreducible element of degree $0$ in $A[T]$. When such a degree-$0$
  prime divides $4$ or $n$ (for example $2 \in \mathbb{Z}$, or over $R_0[Y_1, \dots]$ when $c$
  divides $4$ or $n$), $\mathfrak{p} \nmid 4$ in the proof (line 352) or $\mathfrak{p} \nmid n$
  can fail, and the valuation equality $v_\mathfrak{p}(U_{\rho n}) = v_\mathfrak{p}(U_\rho)$ can
  fail.
- **Counterexample (`UfdValuation.lean`)**:
  `Papers.arxiv_2410_04957.exists_counterexample_multiplicity_lucasU_rank_mul_charZero_const_prime`
  constructs $R = \mathbb{Z}[X]$ (characteristic $0$ UFD polynomial ring) with regular parameters
  $P = 1 + 2X$, $Q = -1$ (nonzero, coprime, $\deg P = 1 > 0$, $\Delta = (1+2X)^2 + 4 \neq 0$)
  and constant irreducible $\mathfrak{p} = C(2) \in \mathbb{Z}[X]$ ($\deg \mathfrak{p} = 0$).
  Here $U_2 = 1 + 2X$ and $U_3 = 2(2X^2 + 2X + 1)$, so $\rho_U(2) = 3$ and $v_2(U_3) = 1$, whereas
  $U_6 = 2^3(2X^2+2X+1)(1+2X)(X^2+X+1)$ gives $v_2(U_{3 \cdot 2}) = 3 \neq 1$.
- **Amended theorem (`UfdValuation.lean`)**:
  `Papers.arxiv_2410_04957.multiplicity_lucasU_rank_mul_of_charZero` adds the hypothesis
  `0 < ϖ.natDegree` (`\deg(\mathfrak{p}) > 0`), under which the valuation equality holds for any
  UFD $A$ of characteristic $0$ and $R = A[X]$.

### 2. Section 3, Lemma 9 (`main.tex`, lines 369, 405–407)

- **Source statement**: With $A$ a UFD of characteristic $p$, $R = A[T]$, and $P, Q \in R$
  nonzero, coprime, and not both constant, states that $Q_n \in R$ for all $n \geq 1$ and, if
  $p \nmid n$, then $\mathfrak{p} \mid Q_n$ if and only if $n = \rho_U(\mathfrak{p})$.
- **Note**: The proof applies Theorem 3 when $p = 0$ without assuming
  $\deg(\mathfrak{p}) > 0$. Over a non-field UFD $A$ of characteristic $0$, a constant irreducible
  $\mathfrak{p} \in A$ can divide $Q_n$ even though $\rho_U(\mathfrak{p}) < n$. (This does not
  affect the remainder of Section 3, because primitive prime divisors—introduced in Section 1 prose
  at line 69 as irreducible polynomials dividing $U_n$ and no earlier term—are treated via the
  criterion in Section 3 at line 408 requiring $Q_n \notin A$, which concerns positive-degree
  irreducible polynomials.)
- **Counterexample (`CyclotomicDivisibility.lean`)**:
  `Papers.arxiv_2410_04957.exists_counterexample_dvd_lucasCyclotomic_charZero_const_prime` uses
  the same $\mathbb{Z}[X]$ instance $P = 1 + 2X$, $Q = -1$, $\mathfrak{p} = C(2)$ (satisfying all
  Section 3 hypotheses on $P, Q$, with $0 \nmid 6$): here $Q_6 = P^2 - 3Q = 4X^2 + 4X + 4$ is
  divisible by $2$, yet $\rho_U(2) = 3 \neq 6$.
- **Amended theorems (`CyclotomicDivisibility.lean`)**:
  `Papers.arxiv_2410_04957.multiplicity_lucasCyclotomic_eq_ite_rank_of_charZero`,
  `Papers.arxiv_2410_04957.dvd_lucasCyclotomic_iff_lucasIdealRank_eq_of_charZero`,
  `Papers.arxiv_2410_04957.multiplicity_lucasCyclotomic_eq_ite_rank`, and
  `Papers.arxiv_2410_04957.dvd_lucasCyclotomic_iff_lucasIdealRank_eq` add the hypothesis
  `0 < ϖ.natDegree`.

### Proof-Step and Notation Notes

The remaining points reflect typographical slips or implicit conventions in the source text that do
not affect the mathematical truth of the theorems under their standing assumptions:

1. **Section 1, primitive prime divisor definition (line 69)**: the prose writes *"divides $U_n$,
   but no $U_k$ for all $1 \leq k \leq n$"*, where $1 \leq k < n$ is intended
   (`Papers.arxiv_2410_04957.IsPrimitivePrimeDivisor`).
2. **Section 2.1, proof of Proposition 2 (lines 215–220)**: the text attributes the
   reverse inclusion of $(U_m) + (U_n) \subset (U_{(m,n)})$ to Lemma 2, whereas
   Lemma 2 gives $(U_m) + (U_n) \subset (U_{(m,n)})$ and the Euclidean reduction via
   Lemma 3 gives the equality $(U_m) + (U_n) = (U_n) + (U_r)$, establishing both
   inclusions.
3. **Section 2.2, Lemma 7 and Theorem 2 in characteristic `2`
   (lines 300, 318, 327)**: in Lemma 7, $\Delta^{(p^i-1)/2}$ has a half-integer
   exponent when $p = 2$ and $i \geq 1$; as clarified in the proof of Lemma 8
   (line 318), $\Delta = P^2$ in characteristic $2$, so the intended factor in $R$ is $P^{2^i - 1}$
   (`Papers.arxiv_2410_04957.lucasU_two_pow_mul_of_char_two`), and uniformly for all primes
   $p > 0$ the squared identity `Papers.arxiv_2410_04957.lucasU_prime_pow_mul_sq` holds. In
   Theorem 2, $v_\mathfrak{p}(\Delta) = 2 v_\mathfrak{p}(P)$ is even for $p = 2$,
   so $\frac{(p^{v_p(n)}-1)v_\mathfrak{p}(\Delta)}{2}$ is an exact integer; the formalization keeps
   the division by $2$ outside the product
   (`Papers.arxiv_2410_04957.multiplicity_lucasU_rank_mul_of_pos_ringChar`).
4. **Section 2.2, proof of Theorem 2 (line 335)**: writes
   $(U_n, U_{\rho p^{u+1}})$ where $(U_{\rho n}, U_{\rho p^{u+1}})$ is intended.
5. **Section 2.2, proof of Theorem 3 (line 352)**: writes *"for all $m, n \geq 0$"*
   where $k, n \geq 0$ applies to Equation (3).
6. **Section 3, proof of the main theorem (lines 450–459)**:
   - When $2 \deg(P) \neq \deg(Q)$, concluding $\deg(P^2 - \theta_k Q) = \max(2\deg P, \deg Q)$
     requires $\theta_k = 2 + \zeta_n^k + \zeta_n^{-k} \neq 0$, which holds for $0 < k < n/2$
     because $\zeta_n^k \neq -1$ (`Papers.arxiv_2410_04957.two_add_pow_add_sub_ne_zero`).
   - The cases $n = 3, 4, 6$ are verified after assuming $2 \deg(P) = \deg(Q)$, though
     $Q_3 = P^2 - Q$, $Q_4 = P^2 - 2Q$, and $Q_6 = P^2 - 3Q$ hold identically and
     $2 \deg(P) \neq \deg(Q)$ already rules out $Q_n \in A$ for $n \in \{3, 4, 6\}$ when
     $p \nmid n$.
   - The uniqueness conclusion ("at most one of the above can hold") depends on $p \nmid n$: in
     characteristics $2$ and $3$, $P^2 = 2Q + \lambda$ ($n = 4$) and $P^2 = 3Q + \lambda$ ($n = 6$)
     collapse to $P^2 = \lambda$, which would coexist with $n = 2$ ($P = \lambda_0$) without
     $p \nmid n$ (`Papers.arxiv_2410_04957.atMostOne_mainTheoremException`).

## Source & Attribution

- **Title**: *Primitive Divisors of Lucas Sequences in Polynomial Rings*
- **Author**: Joaquim Cera Da Conceição
- **Copyright**: Copyright © 2025 Joaquim Cera Da Conceição (retained under the CC BY 4.0 license).
- **Source**: `arXiv:2410.04957v2` (<https://arxiv.org/abs/2410.04957>, publication date 2025-03-13;
  staged source `main.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (full legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The source preprint and adapted material are provided without
  warranties of any kind (see Section 5 of the CC BY 4.0 legal code,
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2410.04957.lean`,
  `Papers/arxiv-2410.04957/*.lean`), `Papers/arxiv-2410.04957/README.md`, and
  `## Formalization Notes` are an AI-generated formalization adapted from the source
  preprint, with mathematical statements and proofs translated into Lean 4 and repaired where
  noted in `## Formalization Notes`. No endorsement by or affiliation with the original
  author is implied.

## Scope

All definitions, lemmas, propositions, theorems, displayed formulas, and counterexamples in the
compiled body of `main.tex` (Sections 1–3, stopping strictly at
`\end{document}` and excluding `%`-commented text) are formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no additional axioms, and no
imported megatheorems.

The formalization builds on:

- `PaperLib.Algebra.LinearRecurrence.Lucas` (order-two recurrences, `LinearRecurrence.lucasU`,
  `LinearRecurrence.lucasV`, division-free and repeated-root Binet identities, Cassini–Simson and
  discriminant identities, addition/duplication laws, and divisibility along multiples)
- `TauCeti.RingTheory.Polynomial.Cyclotomic.Homogeneous` (homogeneous cyclotomic polynomials
  `TauCeti.homogeneousCyclotomic`)
- `TauCeti.Data.Nat.Totient` (`TauCeti.Nat.totient_le_two_iff`, classifying `φ(n) ≤ 2` as
  `n ∈ {0, 1, 2, 3, 4, 6}`)

Two compiled-source statement discrepancies (Theorem 3 in Section 2.2 and Lemma 9 in
Section 3, both omitting the positive-degree condition `0 < ϖ.natDegree` when `A` is a UFD that is
not a field) are documented with compiling counterexamples over `ℤ[X]` and sharp repaired
statements in `## Formalization Notes`.

## Module Overview

Entry point: `Papers.arxiv_2410_04957` (`Papers/arxiv-2410.04957.lean`); all declarations below
reside in `namespace Papers.arxiv_2410_04957`.

| Module | Paper Section | Key Contents |
|:--- |:--- |:--- |
| `Papers/arxiv-2410.04957/Defs.lean` | Sections 1–3 | `IsDegenerateLucas`, `IsRegularLucas`, `IsDeltaRegularLucas`, `lucasIdealRank`, Binet formulas in `AlgebraicClosure (FractionRing R)`, `IsPrimitivePrimeDivisor`, and existence of positive-degree irreducible divisors over UFDs. |
| `Papers/arxiv-2410.04957/IntegralDomain.lean` | Section 2.1 | Characterization of degeneracy via characteristic roots (Lemma 1), shifted index identity (Proposition 1), divisibility and strong divisibility sequences (Lemma 2, Lemma 3, Lemma 4, Proposition 2), and rank of appearance (Lemma 5, Lemma 6, Proposition 3). |
| `Papers/arxiv-2410.04957/CyclotomicBase.lean` | Section 3 | Universal symmetric cyclotomic polynomials `lucasCyclotomicPoly` and `lucasCyclotomic` (`Q_n`), closed forms for `n = 2, 3, 4, 6`, divisor-product identity Equation (4), half-totient product formula Equation (5), and Lemma 10. |
| `Papers/arxiv-2410.04957/UfdValuation.lean` | Section 2.2 | Prime-power index identities (Lemma 7), discriminant rank criterion (Lemma 8), positive-characteristic valuation formula (Theorem 2), binomial companion expansion Equation (3), and characteristic-zero polynomial valuation theorem (Theorem 3, repaired with `0 < ϖ.natDegree`) with its `ℤ[X]` counterexample. |
| `Papers/arxiv-2410.04957/CyclotomicDivisibility.lean` | Section 3 | `Δ`-regularity from coprime polynomial parameters, non-vanishing and additive Möbius inversion for `lucasCyclotomic`, Lemma 9 (repaired with `0 < ϖ.natDegree` in characteristic `0` plus `ℤ[X]` counterexample), and primitive-divisor existence iff `0 < (lucasCyclotomic P Q n).natDegree`. |
| `Papers/arxiv-2410.04957/MainTheorem.lean` | Sections 1 & 3 | Nonzero coefficients `2 + ζ^k + ζ^(n-k)`, degree positivity for `φ(n) > 2`, Theorem 4 classification `MainTheoremException` (`n ∈ {2, 3, 4, 6}`), uniqueness of the exceptional index, existence for all `n > 6` with `p ∤ n`, both Section 1 counterexamples to Sha's theorem (Theorem 1), and concrete witnesses over `ℤ[X]`, `(ZMod 2)[X]`, `(ZMod 3)[X]`, and `(ZMod 7)[X]`. |

## Source Correspondence

| Compiled Source Item | Lean Declaration(s) |
|:--- |:--- |
| Section 1, Theorem 1 & Counterexample 1 (lines 70–82) | `Papers.arxiv_2410_04957.sha_counterexample_three`, `Papers.arxiv_2410_04957.sha_counterexample_three_charRoots` |
| Section 1, Theorem 1 & Counterexample 2 (lines 70–72, 82–86) | `Papers.arxiv_2410_04957.sha_counterexample_char_seven`, `Papers.arxiv_2410_04957.sha_counterexample_zmod_seven` |
| Section 1, Primitive prime divisor (line 69) | `Papers.arxiv_2410_04957.IsPrimitivePrimeDivisor` |
| Section 2, Binet formulas (lines 108–116) | `Papers.arxiv_2410_04957.exists_charRoots_lucas`, `Papers.arxiv_2410_04957.algebraMap_lucasU_eq_div_of_ne`, `Papers.arxiv_2410_04957.algebraMap_lucasU_eq_nsmul_pow_of_eq`, `Papers.arxiv_2410_04957.algebraMap_lucasV_eq_add_pow` |
| Section 2.1, Lemma 1 | `Papers.arxiv_2410_04957.isDegenerateLucas_iff_exists_rootOfUnity`, `Papers.arxiv_2410_04957.isDegenerateLucas_iff_exists_charRoots_rootOfUnity` |
| Section 2.1, Proposition 1 | `Papers.arxiv_2410_04957.lucasU_sub_index` |
| Section 2.1, Lemma 2 | `Papers.arxiv_2410_04957.span_singleton_lucasU_mul_le` |
| Section 2.1, Lemma 3 | `Papers.arxiv_2410_04957.span_mul_sup_eq_span_sup` |
| Section 2.1, Lemma 4 | `Papers.arxiv_2410_04957.span_Q_sup_span_lucasU_eq_top` |
| Section 2.1, Proposition 2 | `Papers.arxiv_2410_04957.span_sup_eq_top_iff_forall_span_lucasU_sup`, `Papers.arxiv_2410_04957.IsRegularLucas.span_lucasU_sup_eq_gcd` |
| Section 2.1, Lemma 5 | `Papers.arxiv_2410_04957.span_Q_sup_eq_top_or_lucasIdealRank_eq_top` |
| Section 2.1, Lemma 6 | `Papers.arxiv_2410_04957.not_span_succ_sup_span_le_of_isPrime` |
| Section 2.1, Proposition 3 | `Papers.arxiv_2410_04957.span_lucasU_le_iff_rank_dvd`, `Papers.arxiv_2410_04957.span_lucasU_le_iff_toNat_rank_dvd` |
| Section 2.2, Lemma 7 | `Papers.arxiv_2410_04957.lucasU_prime_pow_mul_of_char_ne_two`, `Papers.arxiv_2410_04957.lucasU_two_pow_mul_of_char_two`, `Papers.arxiv_2410_04957.lucasU_prime_pow_mul_sq`, `Papers.arxiv_2410_04957.multiplicity_lucasU_prime_pow_mul` |
| Section 2.2, Lemma 8 | `Papers.arxiv_2410_04957.dvd_discriminant_iff_lucasIdealRank_eq_ringChar` |
| Section 2.2, Theorem 2 | `Papers.arxiv_2410_04957.multiplicity_lucasU_rank_mul_of_pos_ringChar`, `Papers.arxiv_2410_04957.multiplicity_lucasU_rank_mul_of_two_lt_ringChar` |
| Section 2.2, Equation (3) | `Papers.arxiv_2410_04957.two_pow_mul_lucasU_mul`, `Papers.arxiv_2410_04957.two_pow_mul_lucasU_mul_sub_eq_mul_sq` |
| Section 2.2, Theorem 3 | `Papers.arxiv_2410_04957.multiplicity_lucasU_rank_mul_of_charZero`, `Papers.arxiv_2410_04957.exists_counterexample_multiplicity_lucasU_rank_mul_charZero_const_prime` |
| Section 3, `Δ`-regularity (line 369) | `Papers.arxiv_2410_04957.discriminant_ne_zero_of_span_sup_eq_top_of_pos_natDegree`, `Papers.arxiv_2410_04957.isDeltaRegularLucas_of_span_sup_eq_top_of_pos_natDegree`, `Papers.arxiv_2410_04957.isRegularLucas_of_span_sup_eq_top_of_pos_natDegree` |
| Section 3, `Q_n` & Equation (4) | `Papers.arxiv_2410_04957.lucasCyclotomicPoly`, `Papers.arxiv_2410_04957.lucasCyclotomic`, `Papers.arxiv_2410_04957.prod_divisors_lucasCyclotomic_eq_lucasU`, `Papers.arxiv_2410_04957.lucasCyclotomic_dvd_lucasU` |
| Section 3, Lemma 9 | `Papers.arxiv_2410_04957.multiplicity_lucasCyclotomic_eq_ite_rank`, `Papers.arxiv_2410_04957.dvd_lucasCyclotomic_iff_lucasIdealRank_eq`, `Papers.arxiv_2410_04957.exists_counterexample_dvd_lucasCyclotomic_charZero_const_prime` |
| Section 3, PPD degree equivalence (line 408) | `Papers.arxiv_2410_04957.isPrimitivePrimeDivisor_iff_dvd_lucasCyclotomic`, `Papers.arxiv_2410_04957.exists_isPrimitivePrimeDivisor_iff_pos_natDegree_lucasCyclotomic` |
| Section 3, Equation (5) | `Papers.arxiv_2410_04957.halfCoprimeRange`, `Papers.arxiv_2410_04957.two_mul_card_halfCoprimeRange`, `Papers.arxiv_2410_04957.lucasCyclotomic_eq_prod_halfCoprimeRange`, `Papers.arxiv_2410_04957.lucasCyclotomic_eq_prod_halfCoprimeRange_inv` |
| Section 3, Lemma 10 | `Papers.arxiv_2410_04957.units_add_inv_eq_iff`, `Papers.arxiv_2410_04957.add_inv_eq_iff_of_ne_zero` |
| Section 3, Theorem 4 (Main Theorem, lines 435–447) | `Papers.arxiv_2410_04957.MainTheoremException`, `Papers.arxiv_2410_04957.not_exists_isPrimitivePrimeDivisor_iff_mainTheoremException`, `Papers.arxiv_2410_04957.not_exists_isPrimitivePrimeDivisor_iff_mainTheoremException_of_span_sup_eq_top`, `Papers.arxiv_2410_04957.atMostOne_mainTheoremException`, `Papers.arxiv_2410_04957.exists_isPrimitivePrimeDivisor_of_six_lt`, `Papers.arxiv_2410_04957.exists_at_most_one_exceptional_index`, `Papers.arxiv_2410_04957.exists_mem_finset_forall_ne_exists_isPrimitivePrimeDivisor` |
