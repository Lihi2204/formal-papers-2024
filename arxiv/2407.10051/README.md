# The Weight Distributions of Some Linear Codes Derived from Kloosterman Sums

- **Authors**: Mengzhen Zhao, Yanxun Chang
- **arXiv**: [`arXiv:2407.10051v1`](https://arxiv.org/abs/2407.10051) (`cs.IT` / `math.IT`, 13 Jul 2024)
- **Root umbrella module**: `Papers/arxiv_2407_10051.lean`

## Overview and Scope

This directory contains a Lean 4 formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`; zero custom axioms or `megatheorem` imports) of all sound
definitions, lemmas, propositions, theorems, corollaries, tables, and examples from
`arXiv:2407.10051v1`, together with formal counterexamples, refutations, and sharp repairs for two
source claims whose unguarded universal statements fail (see `## Refuted Key Results` and
`## Formalization Notes`).

Let $p$ be a prime, $t > 2$ be a positive integer, $m = 2t$, and $q = p^m$. The paper constructs
$\mathbb{F}_p$-linear codes from the defining set
$$D = \left\{(x, y) \in (\mathbb{F}_q \times \mathbb{F}_q) \setminus \{(0, 0)\} : \mathrm{Tr}_1^m\!\left(x + y^{p^t - 1}\right) = 0\right\}$$
via the trace evaluation map
$$c(a, b) = \left(\mathrm{Tr}_1^m(a x + b y)\right)_{(x, y) \in D} \in \mathbb{F}_p^D,$$
evaluates their weight distributions using Kloosterman sums over $\mathbb{F}_{p^t}$ and the first
two Pless power moments, and proves that the subcodes $C_{D1}$ and $C_{D2}$ are minimal linear codes
satisfying the Ashikhmin--Barg condition $\frac{w_{\min}}{w_{\max}} > \frac{p - 1}{p}$.

Two source claims in `arXiv:2407.10051v1` do not hold unconditionally as stated and are refuted and
sharply repaired under standard Lean axioms (see `## Formalization Notes`):
1. **Theorem 3.1 (Table 1, `main.tex:187`)**: the summed weight
   enumerator $W_{C_D}(1, X) = 1 + A_{w_1} X^{w_1} + A_{w_2} X^{w_2} + A_{w_3} X^{w_3} +
   A_{w_4} X^{w_4}$ holds unconditionally (`weightPolynomial_codeCD`), but $w_2 = w_3 \iff
   S = p - 1$ and $w_2 = w_4 \iff S = -1$. Thus $C_D$ is a four-weight code iff $S \neq p - 1$ and
   $S \neq -1$ (`card_nonzeroWeights_codeCD_eq_four_iff`), and collapses to a three-weight code
   otherwise; for $(p, t) = (2, 4)$ ($m = 8$, $q = 256$), `counterexample_theorem3_1_two_four` and
   `exists_counterexample_theorem3_1_two_four` prove $S = 1 = p - 1$, $w_2 = w_3 = 15360$,
   $A_{15360}(C_D) = 136$ (vs. separate Table 1 rows $1$ and $135$), and $3$ nonzero weights.
2. **Corollary 3.2 (Table 2, and proof lines 442--444)**: the proof step claiming
   $\overline{d}^\perp \ge 2$ ($A_1(C_{D2}^\perp) = 0$) fails for some monic irreducible polynomials
   of degree $2t$. We prove the general Pless-moment weight distribution formula
   (`weightDistribution_codeCD2_general`), the dichotomy $A_1(C_{D2}^\perp) \in \{0, p - 1\}$,
   the sharp equivalence that Table 2 holds iff $A_1(C_{D2}^\perp) = 0$
   (`weightDistribution_codeCD2_eq_table2_iff`, verified for $X^6 + X + 1$ in Example 3.3),
   unconditional three-weight, $d(C_{D2}) = w_3$, $w_{\max}(C_{D2}) = w_4$, and Section 5 minimality
   properties, and a formal counterexample (`counterexample_corollary3_2_x6_add_x3_add_1`,
   `exists_counterexample_corollary3_2`) for $g(X) = X^6 + X^3 + 1 \in \mathbb{F}_2[X]$ where
   $A_1(C_{D2}^\perp) = 1$.

## Refuted Key Results

- **Theorem 3.1 (`main.tex:187`, `arXiv:2407.10051v1`)**:
  Refutes the claim that $C_D$ is unconditionally a four-weight linear code for every prime $p$
  and $t > 2$ via `Papers.arxiv_2407_10051.not_forall_card_nonzeroWeights_codeCD_eq_four`,
  `Papers.arxiv_2407_10051.counterexample_theorem3_1_two_four`, and
  `Papers.arxiv_2407_10051.exists_counterexample_theorem3_1_two_four` (at $(p, t) = (2, 4)$,
  $S = 1 = p - 1$ and $w_2 = w_3 = 15360$, so $C_D$ has $3$ nonzero weights); sharp repairs are
  proved in `Papers.arxiv_2407_10051.weightDistribution_codeCD_eq`,
  `Papers.arxiv_2407_10051.weightPolynomial_codeCD`, and
  `Papers.arxiv_2407_10051.card_nonzeroWeights_codeCD_eq_four_iff` (see
  `## Formalization Notes`).
  Downstream impact: None — all downstream results in `arXiv:2407.10051v1`
  (Corollaries 3.1--3.2, Examples 3.1--3.3, and Section 5) hold independently of the four-weight
  assumption and are formalized.

- **Corollary 3.2 (Table 2, and proof step $\overline{d}^\perp \ge 2$, `main.tex:228`, `arXiv:2407.10051v1`)**:
  Refutes the claim that $\overline{d}^\perp \ge 2$ ($A_1(C_{D2}^\perp) = 0$) and the Table 2
  weight distribution hold for every root $\alpha$ of every monic irreducible polynomial of degree
  $m = 2t$ over $\mathbb{F}_p$ via
  `Papers.arxiv_2407_10051.not_forall_weightDistribution_codeCD2_eq_table2`,
  `Papers.arxiv_2407_10051.weightDistribution_one_euclideanDual_codeCD2_polyX6AddX3Add1`,
  `Papers.arxiv_2407_10051.counterexample_corollary3_2_x6_add_x3_add_1`, and
  `Papers.arxiv_2407_10051.exists_counterexample_corollary3_2` (for
  $g(X) = X^6 + X^3 + 1 \in \mathbb{F}_2[X]$, $A_1(C_{D2}^\perp) = 1$ and
  $W_{C_{D2}}(1, X) = 1 + 28 X^{960} + 2015 X^{1024} + 4 X^{1216}$); sharp repairs are proved in
  `Papers.arxiv_2407_10051.weightDistribution_codeCD2_general`,
  `Papers.arxiv_2407_10051.weightDistribution_one_euclideanDual_codeCD2_eq_zero_or_sub_one`,
  `Papers.arxiv_2407_10051.weightDistribution_codeCD2_of_dual_one_eq_zero`, and
  `Papers.arxiv_2407_10051.weightDistribution_codeCD2_eq_table2_iff` (see
  `## Formalization Notes`).
  Downstream impact: None — the three-weight property
  (`Papers.arxiv_2407_10051.card_nonzeroWeights_codeCD2_eq_three`), minimum and maximum weights
  (`Papers.arxiv_2407_10051.hammingMinDist_codeCD2`,
  `Papers.arxiv_2407_10051.maxNonzeroWeight_codeCD2`), Example 3.3
  (`Papers.arxiv_2407_10051.example3_3_codeCD2_x6_add_x_add_1`), and Section 5 minimality
  (`Papers.arxiv_2407_10051.isMinimalCode_one_codeCD2`) hold unconditionally and are formalized.

## Formalization Notes

### 1. Theorem 3.1 (`main.tex:187`, `arXiv:2407.10051v1`): Weight Collision $w_2 = w_3$ When $S = p - 1$

For every prime $p$ and integer $t > 2$ ($m = 2t$, $q = p^m$), the defining-set code $C_D$ has
length $n = p^{2m - 1} - 1$, dimension $2m$, and summed weight enumerator
$$W_{C_D}(1, X) = 1 + A_{w_1} X^{w_1} + A_{w_2} X^{w_2} + A_{w_3} X^{w_3} + A_{w_4} X^{w_4}$$
where $w_1, w_2, w_3, w_4$ and $A_{w_1}, A_{w_2}, A_{w_3}, A_{w_4}$ are the four Table 1 rows
(`weightDistribution_codeCD_eq`, `weightPolynomial_codeCD`). Moreover, $w_3 < w_1 < w_4$ and
$w_2 \neq w_1$ hold unconditionally for all primes $p$ and $t > 2$.

However, the weight $w_2$ need not be distinct from $w_3$ or $w_4$:
$$w_2 - w_3 = p^{m - 2} p^t (p - 1 - S), \qquad w_4 - w_2 = p^{m - 2} p^t (S + 1).$$
Thus $w_2 = w_3 \iff S = p - 1$ (`weightW2_ne_weightW3_iff`) and $w_2 = w_4 \iff S = -1$
(`weightW2_ne_weightW4_iff`). Since $S = p |\{x \in \Delta : \mathrm{Tr}_1^m(x) = 0\}| - (p^t + 1)
\equiv -1 \pmod{p}$, both $S = p - 1$ and $S = -1$ satisfy the congruence mod $p$, and the
collision $S = p - 1$ occurs within the standing hypotheses ($p$ prime and $t > 2$).

Specifically, for $p = 2$ and $t = 4$ ($m = 8$, $q = 256$), the Carlitz--Waring expansion gives
$$S = \sum_{i = 0}^{2} (-1)^{4 - i} \frac{4}{4 - i} \binom{4 - i}{i} 2^i = 1 - 8 + 8 = 1 = p - 1.$$
Consequently, $w_1 = 16384$, $w_2 = w_3 = 15360$, and $w_4 = 17408$; the Table 1 rows for $w_2$
(frequency $p - 1 = 1$) and $w_3$ (frequency $135$) combine into a single weight $15360$ of
multiplicity $A_{15360}(C_D) = 1 + 135 = 136$, so $C_D$ is a three-weight linear code with
weight enumerator
$$W_{C_D}(1, X) = 1 + 136 X^{15360} + 65279 X^{16384} + 120 X^{17408}.$$
This is formalized under standard Lean axioms in `deltaCharSumInt_two_four`,
`counterexample_theorem3_1_two_four`, `exists_counterexample_theorem3_1_two_four` (on
`GaloisField 2 8`), and `not_forall_card_nonzeroWeights_codeCD_eq_four`, while the sharp four-weight
characterization and three-weight collision formulas are proved in
`card_nonzeroWeights_codeCD_eq_four_iff`, `card_nonzeroWeights_codeCD_eq_three_of_eq_sub_one`, and
`card_nonzeroWeights_codeCD_eq_three_of_eq_neg_one`.

### 2. Corollary 3.2 (`main.tex:228,442`, `arXiv:2407.10051v1`): Dual Minimum Distance $\overline{d}^\perp = 1$ and Table 2 Shift

In Corollary 3.2, $t > 2$, $m = 2t$, $\alpha$ is a root of a monic irreducible polynomial of degree
$m$ over $\mathbb{F}_p$, and $C_{D2}$ is spanned by the codewords corresponding to the
$(2m - 1)$-dimensional parameter subspace
$$P_{D2}(\alpha) = \left\{\left(\sum_{i=1}^{m-1} \lambda_i \alpha^i + \nu,\ \sum_{i=1}^{m-1} \mu_i \alpha^i + \nu\right) : \lambda_i, \mu_i, \nu \in \mathbb{F}_p\right\} \subset \mathbb{F}_q \times \mathbb{F}_q$$
in the power basis $(1, \alpha, \dots, \alpha^{m - 1})$ of $\mathbb{F}_q$ over $\mathbb{F}_p$.

In Section 4 (`main.tex:442-444`), the proof asserts
$\overline{d}^\perp \ge 2$ ($A_1(C_{D2}^\perp) = 0$) by arguing that
$\{(\sum_{i=1}^{m-1} \lambda_i \alpha^i + \nu) x_0 + (\sum_{i=1}^{m-1} \mu_i \alpha^i + \nu) y_0\}
= \mathbb{F}_q$ when $x_0 \neq 0$. However, the scalar $\nu \in \mathbb{F}_p$ is shared between
the two coordinates, so $P_{D2}(\alpha)$ has codimension $1$ in $\mathbb{F}_q \times \mathbb{F}_q$.
Under the nondegenerate trace pairing $((a, b), (x, y)) \mapsto \mathrm{Tr}_1^m(a x + b y)$, the
functional $(a, b) \mapsto \mathrm{Tr}_1^m(a x_0 + b y_0)$ vanishes on $P_{D2}(\alpha)$ precisely
when $y_0 = -x_0$ and $x_0 = \lambda z_\alpha$ ($\lambda \in \mathbb{F}_p$), where
$z_\alpha \in \mathbb{F}_q^\times$ satisfies $\mathrm{Tr}_1^m(\alpha^i z_\alpha) = \delta_{i, 0}$
for $0 \le i \le m - 1$ (`forall_mem_paramSubspaceCD2_trace_zero_imp`).

A nonzero pair $(x_0, -x_0)$ with $x_0 = \lambda z_\alpha$ ($\lambda \in \mathbb{F}_p^\times$)
belongs to $D$ if and only if
$$\mathrm{Tr}_1^m\!\left(x_0 + (-x_0)^{p^t - 1}\right) = \lambda + \mathrm{Tr}_1^m\!\left(z_\alpha^{p^t - 1}\right) = 0.$$
- When $\mathrm{Tr}_1^m(z_\alpha^{p^t - 1}) = 0$ (as for $f(X) = X^6 + X + 1 \in \mathbb{F}_2[X]$ in
  Example 3.3, where $z_\alpha = \alpha^5 + 1$ satisfies $\mathrm{Tr}_1^6(z_\alpha^7) = 0$),
  $A_1(C_{D2}^\perp) = 0$, $\overline{d}^\perp \ge 2$, and Table 2 holds
  (`weightDistribution_one_euclideanDual_codeCD2_polyX6AddXAdd1`, `example3_3_codeCD2_x6_add_x_add_1`).
- When $\mathrm{Tr}_1^m(z_\alpha^{p^t - 1}) \neq 0$, taking
  $\lambda = -\mathrm{Tr}_1^m(z_\alpha^{p^t - 1}) \in \mathbb{F}_p^\times$ yields a unique point
  $(x_0, -x_0) \in D$ orthogonal to $C_{D2}$, giving $A_1(C_{D2}^\perp) = p - 1$ and
  $\overline{d}^\perp = 1$. By the second Pless power moment (`pless_power_moment_one`), the
  frequencies of $w_3$ and $w_4$ shift by $\pm A_1(C_{D2}^\perp) p^{t - 1}$
  (`weightDistribution_codeCD2_general`). In particular, for $p = 2, t = 3, m = 6$ and the monic
  irreducible polynomial $g(X) = X^6 + X^3 + 1 \in \mathbb{F}_2[X]$, any root
  $\alpha \in \mathbb{F}_{64}$ satisfies $z_\alpha = \alpha^6$ and $(\alpha^6, \alpha^6) \in D$,
  giving $A_1(C_{D2}^\perp) = 1$, $d(C_{D2}^\perp) = 1$, and
  $$W_{C_{D2}}(1, X) = 1 + 28 X^{960} + 2015 X^{1024} + 4 X^{1216}$$
  (whereas Table 2 lists $1 + 24 X^{960} + 2015 X^{1024} + 8 X^{1216}$), formalized in
  `weightDistribution_one_euclideanDual_codeCD2_polyX6AddX3Add1`,
  `counterexample_corollary3_2_x6_add_x3_add_1`, `exists_counterexample_corollary3_2`, and
  `not_forall_weightDistribution_codeCD2_eq_table2`. The sharp equivalence
  `weightDistribution_codeCD2_eq_table2_iff` and unconditional three-weight, $d(C_{D2}) = w_3$,
  $w_{\max}(C_{D2}) = w_4$, and Section 5 minimality properties hold across all monic irreducible
  polynomials of degree $2t$.

### 3. Lemma 2.3 Domain Notation (`main.tex:154`, `arXiv:2407.10051v1`)

In Lemma 2.3 (Carlitz--Waring expansion, Lidl--Niederreiter, *Finite Fields*, Theorem 5.46),
`main.tex:154` prints $a \in F_q^*$ where the domain of the prime-field Kloosterman sum $K_1(a)$ is
$a \in F_p^*$. Accordingly, `kloostermanSumCanonical_eq_carlitz_waring` is stated for
$a \in \mathbb{F}_p^\times$ (and `kloostermanSum_comp_trace_eq_carlitz_waring` holds over any
finite field extension $E / F$), which directly supplies the $a = z^2 \in \mathbb{F}_p^\times$
instances needed in Section 4.

## Section-to-Module Mapping

| Paper Section | Source Items | Lean Module |
| :--- | :--- | :--- |
| Section 2 (Preliminaries, lines 90--178) | Quadratic tower $\mathbb{F}_p \subset \mathbb{F}_{p^t} \subset \mathbb{F}_q$, traces $\mathrm{Tr}_1^m, \mathrm{Tr}_t^m, \mathrm{Tr}_1^t$, canonical additive characters $\chi, \chi_l$, subgroup $\Delta = \langle \beta \rangle$, coset representatives $\Gamma$, unique decomposition $x = u v$, Kloosterman sum $K_l(a)$, Lemmas 2.1, 2.2, 2.3 (Carlitz--Waring), 2.4, 2.5, and 2.6 | `Papers/arxiv_2407_10051/Preliminaries.lean` |
| Sections 3 & 4 (Defining set, $S$, Lemmas 4.1--4.2) | Defining set $D$ (Eq. (3.1)), Lemma 4.1, exponential sum $S$ and Equation (4.4), zero-count $N(a, b)$ and Lemma 4.2 | `Papers/arxiv_2407_10051/DefiningSetCode.lean` |
| Sections 3 & 4 (Theorem 3.1, Table 1, Lemma 4.3) | Linear code $C_D$, injectivity and dimension $2m$, Lemma 4.3, Theorem 3.1 (Table 1), sharp 4-weight vs. 3-weight characterization | `Papers/arxiv_2407_10051/CodeCD.lean` |
| Sections 3, 4 & 5 (Corollaries 3.1 & 3.2, Minimality) | Subcode $C_{D1}$, Corollary 3.1; subspace $H_\alpha$, $P_{D2}(\alpha)$, subcode $C_{D2}$, Corollary 3.2 (Table 2); Section 5 Ashikhmin--Barg condition and minimality of $C_{D1}, C_{D2}$ | `Papers/arxiv_2407_10051/MinimalSubcodes.lean` |
| Section 3 (Examples 3.1--3.3) & Counterexamples | Examples 3.1, 3.2, and 3.3, Theorem 3.1 counterexample ($(p, t) = (2, 4)$), Corollary 3.2 counterexample ($X^6 + X^3 + 1$), and closed non-vacuity witnesses on `GaloisField 2 6` and `GaloisField 2 8` | `Papers/arxiv_2407_10051/Examples.lean` |

## Main Declarations

| Source Reference | Mathematical Statement | Lean Declaration |
| :--- | :--- | :--- |
| Section 2, lines 92--109 | Subfield $\mathbb{F}_{p^t}$, traces $\mathrm{Tr}_1^m, \mathrm{Tr}_t^m, \mathrm{Tr}_1^t$, subgroup $\Delta = \langle \beta \rangle$, coset representatives $\Gamma$, unique decomposition $\mathbb{F}_q^\times = \mathbb{F}_{p^t}^\times \cdot \Gamma$, and Kloosterman sum $K_l(a)$ | `subfieldFt`, `trace1m`, `tracetm`, `trace1t`, `betaOfGen`, `deltaSet`, `gammaSet`, `existsUnique_subfieldFt_mul_gammaSet`, `kloostermanSumCanonical` |
| Lemma 2.1 | Weil bound $\lvert K_l(a)\rvert \le 2\sqrt{p^l}$ for $a \in \mathbb{F}_{p^l}^\times$ | `norm_kloostermanSumCanonical_le` |
| Lemma 2.2 | $\sum_{x \in \Delta} \chi(a x) = -K_t(a^2)$ for $a \in \mathbb{F}_{p^t}^\times$ | `sum_deltaSet_stdAddChar_eq_neg_kloostermanSumCanonical` |
| Lemma 2.3 (lines 153--155) | Carlitz--Waring expansion $K_t(a) = -\sum_{i = 0}^{\lfloor t / 2 \rfloor} (-1)^{t - i} \frac{t}{t - i} \binom{t - i}{i} p^i (K_1(a))^{t - 2i}$ for $a \in \mathbb{F}_p^\times$ | `kloostermanSumCanonical_eq_carlitz_waring` |
| Lemma 2.4 | For every $a \in \mathbb{F}_q^\times$, there is a unique $v_a \in \Gamma$ such that $\mathrm{Tr}_t^m(a v_a) = 0$ | `existsUnique_mem_gammaSet_tracetm_mul_eq_zero`, `gammaTraceZeroRep` |
| Lemma 2.5 | First two Pless power moments $\sum_{j = 0}^n A_j = p^k$ and $\sum_{j = 0}^n j A_j = p^{k - 1}(p n - n - A_1^\perp)$ | `pless_power_moment_zero`, `pless_power_moment_one` |
| Lemma 2.6 | Character orthogonality $\sum_{x \in E} \psi(z x) = \lvert E\rvert \delta_{z, 0}$ | `sum_addChar_mul_eq_ite` |
| Lemma 4.1 | Defining set $D$ (Eq. (3.1)) has cardinality $n = \lvert D\rvert = p^{2m - 1} - 1$ | `definingSet`, `card_definingSet_eq_charSum`, `card_definingSet` |
| Lemma 4.2 | Four-case evaluation of $N(a, b) = \lvert\{(x, y) \in D : \mathrm{Tr}_1^m(a x + b y) = 0\}\rvert$ for $(a, b) \neq (0, 0)$ | `zeroCountD`, `zeroCountD_of_not_memBaseFieldUnits`, `zeroCountD_of_memBaseFieldUnits_zero`, `zeroCountD_of_memBaseFieldUnits_trace_zero`, `zeroCountD_of_memBaseFieldUnits_trace_ne_zero`, `zeroCountD_eq_ite` |
| Lemma 4.3 | Dual minimum distance bounds $2 \le d(C_D^\perp) \le 4$ and $A_1(C_D^\perp) = 0$ | `weightDistribution_one_euclideanDual_codeCD`, `hammingMinDist_euclideanDual_codeCD_bounds` |
| Equation (4.4) | Exponential sum $S = \sum_{z \in \mathbb{F}_p^\times} \sum_{x \in \Delta} \chi(z x)$ and bound $\lvert S\rvert \le 2(p - 1)\sqrt{p^t}$ | `deltaCharSum`, `deltaCharSumInt`, `deltaCharSum_eq_carlitz_waring`, `norm_deltaCharSum_le`, `abs_deltaCharSumInt_le` |
| Theorem 3.1 (Table 1) | Code $C_D$ has parameters $[p^{2m - 1} - 1, 2m]$, unconditional weight polynomial, and $4$ nonzero weights iff $S \neq p - 1, -1$ ($3$ nonzero weights otherwise) | `codeCD`, `finrank_codeCD`, `weightDistribution_codeCD_eq`, `weightPolynomial_codeCD`, `card_nonzeroWeights_codeCD_eq_four_iff`, `card_nonzeroWeights_codeCD_eq_three_of_eq_sub_one`, `card_nonzeroWeights_codeCD_eq_three_of_eq_neg_one` |
| Theorem 3.1 Counterexample | For $(p, t) = (2, 4)$, $S = 1 = p - 1$, $w_2 = w_3 = 15360$, $A_{15360}(C_D) = 136$, $C_D$ is a $3$-weight code, and universal 4-weight refutation | `deltaCharSumInt_two_four`, `counterexample_theorem3_1_two_four`, `exists_counterexample_theorem3_1_two_four`, `not_forall_card_nonzeroWeights_codeCD_eq_four` |
| Example 3.1 (lines 208--211) | For $p = 2$, $K_1(1) = 1$, general $S$ formula, and at $t = 3$: $S = 5$, $[2047, 12, 448]$, $W_{C_D}(1, X) = 1 + X^{448} + 49 X^{960} + 4031 X^{1024} + 14 X^{1216}$ | `kloostermanSumCanonical_zmod_two_one`, `deltaCharSum_two`, `deltaCharSum_two_three`, `finrank_codeCD_two_three`, `hammingMinDist_codeCD_two_three`, `weightPolynomial_codeCD_two_three` |
| Corollary 3.1 | For $T \cap \mathbb{F}_p = \{0\}$ with $\lvert T\rvert = p^r$ ($\dim_{\mathbb{F}_p}(T) = r$), $C_{D1}$ is a $[p^{2m - 1} - 1, m + r]$ code with constant weight $p^{2m - 2}(p - 1)$ | `codeCD1`, `finrank_codeCD1`, `finrank_eq_of_natCard_eq_pow`, `hammingNorm_eq_weightW1_of_mem_codeCD1`, `weightDistribution_codeCD1`, `weightPolynomial_codeCD1`, `hammingMinDist_codeCD1` |
| Example 3.2 (lines 221--224) | For $(p, t) = (2, 3)$, $f(X) = X^6 + X + 1$, and $T = \mathrm{span}_{\mathbb{F}_2}\{\alpha, \dots, \alpha^5\}$, $C_{D1}$ is a $[2047, 11]$ constant-weight $1024$ code | `example3_2_codeCD1` |
| Corollary 3.2 (Table 2) | Subcode $C_{D2}$ has parameters $[p^{2m - 1} - 1, 2m - 1]$, general weight distribution, Table 2 iff $A_1(C_{D2}^\perp) = 0$, and unconditional $3$-weight, $d(C_{D2}) = w_3$, $w_{\max}(C_{D2}) = w_4$ | `codeCD2`, `codeCD2_eq_span_generators`, `finrank_codeCD2`, `weightDistribution_codeCD2_general`, `weightDistribution_codeCD2_of_dual_one_eq_zero`, `weightDistribution_codeCD2_eq_table2_iff`, `weightPolynomial_codeCD2_of_dual_one_eq_zero`, `card_nonzeroWeights_codeCD2_eq_three`, `hammingMinDist_codeCD2`, `maxNonzeroWeight_codeCD2` |
| Example 3.3 (lines 266--269) | For $(p, t) = (2, 3)$ and $f(X) = X^6 + X + 1$, $A_1(C_{D2}^\perp) = 0$ and $C_{D2}$ is a $[2047, 11, 960]$ three-weight code with $W_{C_{D2}}(1, X) = 1 + 24 X^{960} + 2015 X^{1024} + 8 X^{1216}$ | `weightDistribution_one_euclideanDual_codeCD2_polyX6AddXAdd1`, `example3_3_codeCD2_x6_add_x_add_1`, `exists_example3_1_3_2_3_3`, `exists_joint_main_theorems_witness` |
| Corollary 3.2 Counterexample | For $(p, t) = (2, 3)$ and $g(X) = X^6 + X^3 + 1$, $g$ is monic irreducible of degree $6$, $A_1(C_{D2}^\perp) = 1$, $d(C_{D2}^\perp) = 1$, $W_{C_{D2}}(1, X) = 1 + 28 X^{960} + 2015 X^{1024} + 4 X^{1216}$, and universal Table 2 refutation | `weightDistribution_one_euclideanDual_codeCD2_polyX6AddX3Add1`, `counterexample_corollary3_2_x6_add_x3_add_1`, `exists_counterexample_corollary3_2`, `not_forall_weightDistribution_codeCD2_eq_table2` |
| Section 5 (lines 454--469) | Ashikhmin--Barg condition $\frac{w_{\min}}{w_{\max}} > \frac{p - 1}{p}$ and universal codeword / $1$-code minimality of $C_{D1}$ and $C_{D2}$ | `ashikhminBarg_codeCD1`, `isMinimalCodeword_codeCD1`, `isMinimalCode_one_codeCD1`, `mul_weightW4_lt_mul_weightW3`, `ashikhminBarg_ratio_codeCD2`, `isMinimalCodeword_codeCD2`, `isMinimalCode_one_codeCD2` |

## Source & Attribution

- **Title**: *The weight distributions of some linear codes derived from Kloosterman sums*
- **Author(s)**: Mengzhen Zhao, Yanxun Chang
- **Copyright**: Copyright © 2024 Mengzhen Zhao, Yanxun Chang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.10051 (`arXiv:2407.10051v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2407_10051.lean`, `Papers/arxiv_2407_10051/Preliminaries.lean`, `Papers/arxiv_2407_10051/DefiningSetCode.lean`, `Papers/arxiv_2407_10051/CodeCD.lean`, `Papers/arxiv_2407_10051/MinimalSubcodes.lean`, `Papers/arxiv_2407_10051/Examples.lean`) and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
