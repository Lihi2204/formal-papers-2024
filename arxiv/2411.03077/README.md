# Enumeration Modulo 4 of Overpartitions Wherein Only Even Parts May Be Overlined

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *"Enumeration Modulo 4 of Overpartitions Wherein Only Even Parts
May Be Overlined"* by Aidan Carlson, Brian Hopkins, and James A. Sellers (`arXiv:2411.03077v1`).

## Formalization Notes

All theorem statements (Theorems 1–5) and all displayed generating-function and enumeration
identities in Aidan Carlson, Brian Hopkins, and James A. Sellers, *"Enumeration Modulo 4 of
Overpartitions Wherein Only Even Parts May Be Overlined"* (`arXiv:2411.03077v1`, *Discrete Math.
Lett.* 14 (2024), 95–102) hold mathematically as stated for all integers $n \ge 0$. During
formalization, two minor index/table discrepancies were noted in auxiliary prose and an illustrative
table in Section 4; neither affects any theorem statement or enumerative conclusion.

### 1. Inline Endpoint Formulas for Franklin's Exceptional Partitions (Section 4, Proof of Theorem 4)

- **Source location**: `main.tex` (`arXiv:2411.03077v1`), Section 4,
  proof of Theorem 4, lines 472–474.
- **Source text**: For $n = \omega_m$ with $\omega_m = m(3m + 1)/2$, the proof lists the image in
  $Q(n)$ where Franklin's involution is undefined as:
  - for $n = \omega_{4k}$: $(8k, 8k - 1, \dots, 4k + 1)$ if $k > 0$ or $(8k - 1, 8k - 2, \dots, 4k)$
    if $k < 0$;
  - for $n = \omega_{4k + 1}$: $(8k + 2, 8k + 1, \dots, 4k + 2)$ if $k > 0$ and
    $(8k + 1, 8k, \dots, 4k + 1)$ if $k < 0$;
  - for $n = \omega_{4k + 2}$: $(8k + 4, 8k + 3, \dots, 4k + 2)$ or
    $(8k + 5, 8k + 4, \dots, 4k + 3)$;
  - for $n = \omega_{4k + 3}$: $(8k + 6, 8k + 5, \dots, 4k + 3)$ or
    $(8k + 7, 8k + 6, \dots, 4k + 4)$.
- **Observation**: Recall that the unique distinct-part partition of $\omega_m$ on which Franklin's
  involution is undefined has parts $(2t, 2t - 1, \dots, t + 1)$ when $m = t \ge 0$ (empty at
  $m = 0$) and $(2t - 1, 2t - 2, \dots, t)$ when $m = -t < 0$ ($t > 0$):
  1. When $k < 0$ in the $4k$ and $4k + 1$ cases (e.g. $k = -1$), the written endpoints $8k - 1 =
     -9$ and $8k + 1 = -7$ are negative because $t = -m > 0$ requires negating $m$ (for $k = -1$,
     $\omega_{-4} = 22$ has exceptional partition $(7, 6, 5, 4)$ and $\omega_{-3} = 12$ has
     exceptional partition $(5, 4, 3)$, consistent with Table 2). In addition, $k = 0$ gives the
     empty partition $()$ at $\omega_0 = 0$ and $(2)$ at $\omega_1 = 2$.
  2. In the $4k + 2$ and $4k + 3$ cases, at $k = 0$ ($\omega_2 = 7$ and $\omega_3 = 15$), the
     written intervals $(4, 3, 2)$ and $(5, 4, 3)$ sum to $9$ and $12$ rather than $7$ (whereas
     Table 7 uses $(4, 3)$), and $(6, 5, 4, 3)$ and $(7, 6, 5, 4)$ sum to $18$ and $22$ rather than
     $15$.
- **Formal verification and repaired parameterization (`Papers/arxiv_2411_03077/Franklin.lean`)**:
  - Counterexample at $k = 0$ and $k = -1$:
    `Papers.arxiv_2411_03077.franklin_exceptional_interval_discrepancy_at_zero`.
  - Repaired interval formulas for `franklinExceptional (4 * k + r)` across all $r \in \{0, 1, 2,
    3\}$ and both $k \ge 0$ and $k < 0$:
    - $m = 4k$: $(8k, \dots, 4k + 1)$ for $k \ge 0$
      (`parts_franklinExceptional_four_mul_of_nonneg`) and $(-8k - 1, \dots, -4k)$ for $k < 0$
      (`parts_franklinExceptional_four_mul_of_neg`);
    - $m = 4k + 1$: $(8k + 2, \dots, 4k + 2)$ for $k \ge 0$
      (`parts_franklinExceptional_four_mul_add_one_of_nonneg`) and $(-8k - 3, \dots, -4k - 1)$ for
      $k < 0$ (`parts_franklinExceptional_four_mul_add_one_of_neg`);
    - $m = 4k + 2$: $(8k + 4, \dots, 4k + 3)$ for $k \ge 0$
      (`parts_franklinExceptional_four_mul_add_two_of_nonneg`) and $(-8k - 5, \dots, -4k - 2)$ for
      $k < 0$ (`parts_franklinExceptional_four_mul_add_two_of_neg`);
    - $m = 4k + 3$: $(8k + 6, \dots, 4k + 4)$ for $k \ge 0$
      (`parts_franklinExceptional_four_mul_add_three_of_nonneg`) and $(-8k - 7, \dots, -4k - 3)$
      for $k < 0$ (`parts_franklinExceptional_four_mul_add_three_of_neg`).
  - Because `franklinExceptional m` is in every case the unique unpaired partition in
    $Q(\omega_m)$ (`franklinMap_eq_self_iff`), Theorem 4 (`d2eCount_mod_two`, `d2oCount_mod_two`)
    holds exactly as stated.

### 2. Transposed Partner Entries in Table 8 for $D_2(8)$ (Section 4)

- **Source location**: `main.tex` (`arXiv:2411.03077v1`), Section 4,
  Table 8, lines 519 and 522.
- **Source text**: Table 8 lists the pairings
  $$(4, \overline{2}, 1, 1) \leftrightarrow (4, \overline{2}, 2) \qquad \text{and} \qquad
    (\overline{2}, 2, 2, 2) \leftrightarrow (\overline{2}, 2, 2, 1, 1)$$
  under the involution of Theorem 5.
- **Observation**: By the definition of Theorem 5's involution (`main.tex`, lines 502–503) and van
  Leeuwen's involution (`main.tex`, lines 284–293), when the nonoverlined subpartition $\mu$ lies in
  $R(m) = P(m) \setminus Q_o(m)$, one selects the least odd integer $m_0$ whose $2^k m_0$ parts are
  nonempty and not a single $m_0$, and then acts on the **maximal** exponent $k$ with $2^k m_0 \in
  \mu$:
  1. For $(4, \overline{2}, 1, 1) \in D_2^e(8)$, the nonoverlined subpartition is $\mu = (4, 1, 1)
     \in R(6)$, which has $m_0 = 1$ and maximal exponent $k = 2$ (part $4 = 2^2 \cdot 1$, occurring
     once); splitting $4$ into $(2, 2)$ yields $L(4, 1, 1) = (2, 2, 1, 1)$, so $(4, \overline{2}, 1,
     1)$ is paired with $(\overline{2}, 2, 2, 1, 1) \in D_2^o(8)$ (matching how Table 4 pairs
     $(4, 2, 1, 1)$ with $(2^3, 1, 1)$).
  2. For $(\overline{2}, 2, 2, 2) \in D_2^e(8)$, the nonoverlined subpartition is $\mu = (2, 2, 2)
     \in R(6)$, which has $m_0 = 1$ and maximal exponent $k = 1$ (part $2 = 2^1 \cdot 1$, occurring
     three times); merging two copies of $2$ into $4$ yields $L(2, 2, 2) = (4, 2)$, so
     $(\overline{2}, 2, 2, 2)$ is paired with $(4, \overline{2}, 2) \in D_2^o(8)$ (matching how
     Table 4 pairs $(2^4)$ with $(4, 2, 2)$).
  Thus the right-hand entries of lines 519 and 522 in Table 8 are simply swapped.
- **Formal verification (`Papers/arxiv_2411_03077/CombinatorialModFour.lean`)**:
  - `Papers.arxiv_2411_03077.mostlyEqualMap_four_two_bar_ones_erratum`
  - `Papers.arxiv_2411_03077.mostlyEqualMap_two_bar_twos_erratum`
  - Theorem 5 (`d2eCount_sub_d2oCount`) and the count $d_2^e(8) = d_2^o(8) = 22$
    (`d2eCount_d2oCount_eight`) hold without change.

## Source & Attribution

- **Title**: *Enumeration modulo 4 of overpartitions wherein only even parts can be overlined*
- **Author(s)**: Aidan Carlson, Brian Hopkins, James A. Sellers
- **Copyright**: Copyright © 2024 Aidan Carlson, Brian Hopkins, James A. Sellers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.03077 (`arXiv:2411.03077`, formalized from `arXiv:2411.03077v1`); DOI: https://doi.org/10.47443/dml.2024.130; Discrete Math. Lett. 14 (2024) 95-102
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, bijection, involution, formal power series identity, and theorem in
`arXiv:2411.03077v1` — including **both** the generating-function proof and the combinatorial proof
of the modulo-$4$ characterization of $d_2(n)$ — is formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorem axioms,
and zero unproved conditional hypotheses.

All declarations specific to this paper live inside `namespace Papers.arxiv_2411_03077` on top of
Mathlib's canonical integer partitions (`Nat.Partition`), Young diagrams (`YoungDiagram`), and
formal power series (`PowerSeries`, `PowerSeries.WithPiTopology`).

## Summary of Main Formalized Results

Let $D_2(n)$ (`evenOverpartitions n`) denote the set of overpartitions of $n \ge 0$ in which only
even parts may be overlined, with cardinality $d_2(n) = |D_2(n)|$ (`evenOverpartitionCount n`),
length-parity refinements $d_2^e(n)$ (`d2eCount n`) and $d_2^o(n)$ (`d2oCount n`), and generalized
pentagonal numbers $\omega_m = m(3m + 1)/2$ (`omega m` for $m \in \mathbb{Z}$):

1. **Generating Function and Two-Colored Partition Interpretation (Section 1)**:
   - Bipartition equivalence $D_2(n) \simeq \bigsqcup_{m \le n} P(m) \times Q_e(n - m)$
     (`evenOverpartitionsEquiv`).
   - Infinite product generating series
     $$\sum_{n = 0}^\infty d_2(n) X^n = \prod_{i \ge 1} \frac{1 + X^{2i}}{1 - X^i}
       = \prod_{i \ge 1} \frac{1}{(1 - X^i)(1 - X^{4i - 2})}$$
     in `PowerSeries.WithPiTopology` (`hasProd_evenOverpartitionSeries`,
     `evenOverpartitionSeries_eq_tprod`, `hasProd_evenOverpartitionSeries_div`,
     `hasProd_evenOverpartitionSeries_colored`), together with equinumerosity with partitions of $n$
     in which parts congruent to $2 \pmod{4}$ may be colored in two ways
     (`card_twoModFourColoredPartitions_eq_evenOverpartitionCount`).
2. **Classical and Modern Partition Bijections and Involutions (Section 2)**:
   - *Glaisher's bijection*: explicit repeated-halving and binary-merging equivalence $G: P_o(n)
     \simeq Q(n)$ (`glaisherEquiv`), fixed-point characterization $Q_o(n)$
     (`glaisherEquiv_eq_self_iff`), and bijective proof of Euler's odd-distinct theorem
     (`card_odds_eq_card_distincts_via_glaisher`).
   - *Euler's pentagonal number theorem and Franklin's involution*: formal power series product-sum
     identity (`tprod_one_sub_X_pow_eq_tsum_omega`), Franklin's Ferrers-diagram involution $F$ on
     $Q(n)$ (`franklinMap`) with exceptional partitions `franklinExceptional m`, and combinatorial
     proof of Legendre's identity $q^e(n) - q^o(n) = (-1)^m$ if $n = \omega_m$ and $0$ otherwise
     (`qeCount_sub_qoCount`).
   - *Sylvester's diagonal-hook bijection*: $S : P(n \mid \text{self-conjugate}) \simeq Q_o(n)$
     (`sylvesterEquiv`, `card_selfConjugates_eq_card_oddDistincts`).
   - *Van Leeuwen's involution*: explicit dyadic split-and-merge involution $L$ on
     $R(n) = P(n) \setminus Q_o(n)$ (`vanLeeuwenMap`, `vanLeeuwenEquiv`), proving $r^e(n) = r^o(n)$
     (`reCount_eq_roCount`).
3. **Half-Conjugation and Parity of $d_2(n)$ (Section 3, Theorems 1 and 3)**:
   - Half-conjugation involution `halfConjugate` fixing overlined parts and conjugating nonoverlined
     parts, closing $D_2(n)$ (`halfConjugate_mem_evenOverpartitions_iff`).
   - Explicit bijection $H(n) \simeq Q(n)$ (`selfHalfConjugatesEquivDistincts`) proving $h(n) =
     q(n)$ (`hCount_eq_card_distincts`, Theorem 3) and deducing the Munagi–Sellers parity
     characterization (`evenOverpartitionCount_mod_two`, Theorem 1):
     $$d_2(n) \equiv \begin{cases} 1 \pmod{2} & \text{if } \exists m \in \mathbb{Z},\; n = \omega_m, \\
       0 \pmod{2} & \text{otherwise.} \end{cases}$$
4. **Modulo-4 Characterization of $d_2(n)$ via Both Proofs (Section 4, Theorems 2, 4, and 5)**:
   - *First proof (generating functions, `GeneratingProof.lean`)*: Prime-power binomial congruence
     $(1 - X^k)^{p^\ell} \equiv (1 - X^{pk})^{p^{\ell - 1}} \pmod{p^\ell}$ for every prime $p$ and
     $k, \ell \ge 1$ (`one_sub_X_pow_prime_pow_zmod`), reduction of $\sum_{n \ge 0} (-1)^n d_2(n)
     X^n$ modulo $4$ to Euler's pentagonal series
     (`rescale_neg_one_evenOverpartitionSeries_zmod_four`), and deduction of Theorem 2
     (`evenOverpartitionCount_mod_four_via_genFun`).
   - *Second proof (combinatorial, `CombinatorialModFour.lean`)*: Length-parity-preserving
     near-involution `mostlyEvenMap` proving Theorem 4 (`d2eCount_mod_two`, `d2oCount_mod_two`),
     length-parity-reversing near-involution `mostlyEqualMap` proving Theorem 5
     (`d2eCount_sub_d2oCount`), and the independent combinatorial deduction of Theorem 2
     (`evenOverpartitionCount_mod_four`):
     $$d_2(n) \equiv \begin{cases}
       1 \pmod{4} & \text{if } \exists k \in \mathbb{Z},\; n = \omega_{4k} \lor n = \omega_{4k + 3}, \\
       3 \pmod{4} & \text{if } \exists k \in \mathbb{Z},\; n = \omega_{4k + 1} \lor n = \omega_{4k + 2}, \\
       0 \pmod{4} & \text{otherwise.}
     \end{cases}$$

## Module Guide

| Paper Section | Lean Module | Contents |
|:--- |:--- |:--- |
| §1, §4 (defs) | `Papers/arxiv_2411_03077/Defs.lean` | Restricted partitions, $D_2(n)$, $d_2(n)$, $d_2^e(n)$, $d_2^o(n)$, bipartition equivalence, generating function Eq. (1.1), colored-partition interpretation, and $\omega_m$ |
| §2.1 | `Papers/arxiv_2411_03077/GlaisherSylvester.lean` | Glaisher's bijection $G$, fixed points $Q_o(n)$, Sylvester's diagonal-hook bijection $S$, worked examples (Table 1, Figure 2, Table 3) |
| §2.1, §4 | `Papers/arxiv_2411_03077/Franklin.lean` | Euler's pentagonal number theorem Eq. (2.1), Franklin's involution $F$, `franklinExceptional`, Legendre's identity Eq. (2.2), Figure 1 & Table 2 examples, $\omega_{4k+r}$ interval formulas |
| §2.2 | `Papers/arxiv_2411_03077/VanLeeuwen.lean` | Van Leeuwen's dyadic split-and-merge involution $L$ on $R(n)$, $r^e(n) = r^o(n)$, and Table 4 examples |
| §1, §3 | `Papers/arxiv_2411_03077/HalfConjugateModTwo.lean` | Half-conjugation, $H(n) \simeq Q(n)$ (Theorem 3), Table 5 examples, and combinatorial proof of Theorem 1 |
| §1, §4 | `Papers/arxiv_2411_03077/GeneratingProof.lean` | Prime-power binomial congruence Eq. (4.1), modulo-$4$ pentagonal series congruence Eq. (4.2), and generating-function proof (Section 4) of Theorem 2 (Section 1) |
| §1, §4 | `Papers/arxiv_2411_03077/CombinatorialModFour.lean` | Near-involutions `mostlyEvenMap` (Theorem 4) and `mostlyEqualMap` (Theorem 5), combinatorial proof of Theorem 2, and Tables 6, 7, 8 checks |
| Umbrella | `Papers/arxiv_2411_03077.lean` | Top-level public export of the formalization |

See `## Formalization Notes` for two minor notes regarding auxiliary prose in the proof of Theorem 4 and two
transposed partner entries in Table 8.
