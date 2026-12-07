# $M$-ary partition polynomials (`arXiv:2403.07477`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Błażej Żmija's paper *$M$-ary partition polynomials* (`arXiv:2403.07477`, `M-ary_partition_polynomials_arxiv.tex`).

## Formalization Notes

The notes below record three mathematical discrepancies identified during the formalization of Błażej Żmija, *$M$-ary partition polynomials* (`arXiv:2403.07477`, compiled source `M-ary_partition_polynomials_arxiv.tex`), each accompanied by a compiling Lean counterexample and a proved repair.

### 1. Exponent in the Mahler functional equation (Section 6, Theorem 6.5, lines 1111–1127)

- **Source statement**: For $k \ge 1$ and $j \in \{1, \dots, k - 1\}$, the printed recurrence defines
  $$P_{k,j}(x) = x^{m^k - m^j} P_{k-1,j}(x) - x^{m^{k-1} - m^{j-1}} P_{k-1,j-1}(x),$$
  and asserts $\sum_{j=0}^k P_{k,j}(x) A_m(k, x^{m^j}) + Q_k(x) = 0$.
- **Note**: In the clearing-of-denominators step in the proof (lines 1151–1157), multiplying by $x^{m^{k-1} - 1} P_{k-1,0}(x)$ cancels a factor of $x$ and divides by $x^{m^j}$, yielding $x^{m^{k-1} - m^j}$ rather than $x^{m^k - m^j}$ in the first term. (Minor typographical slips in the same proof also write $A_m(k-1, x^j)$ for $A_m(k-1, x^{m^j})$ at lines 1135, 1139, 1150, and $P_{k,j}(n)$ for $P_{k,j}(x)$ at line 1168.)
- **Counterexample (`Mahler.lean`)**: For $m = 2$ and $k = 2$, the printed definition `mahlerPaperP 2 2` produces $P_{2,1}^{\mathrm{paper}}(x) = -x^2 - x$, and `mahlerPaper_counterexample` proves that the $x^4$-coefficient of $\sum_{j=0}^2 P_{2,j}^{\mathrm{paper}}(x) A_2(2, x^{2^j}) + Q_2(x)$ equals $1 \ne 0$ (`mahlerPaper_ne_zero`).
- **Repair (`Mahler.lean`)**: Replacing the exponent $m^k - m^j$ by $m^{k-1} - m^j$ (`mahlerP`) yields the valid Mahler functional equation `mahler_equation_mryCoeffSeries` for all $m \ge 2$ and $k \in \mathbb{N}$, which implies `isAutomatic_mryPartCount_mod_prime`.

### 2. Stabilization value in the $s_M$-partition corollary (Section 6, Corollary 6.9, lines 1227–1246)

- **Source statement**: Corollary 6.9 (following Theorem 6.8) states that for every $k \in \mathbb{N}$ and every $n \ge \frac{k m_1}{m_1 - 1}$, $a_M(n - k, n) = s_{M'}(n)$, and its proof writes $S_{M'}(x) = F_{M'}(1/x, x^{m_1})$.
- **Note**: Two separate shifts occur in the printed statement:
  1. The stabilized near-diagonal value depends on $k$ rather than $n$.
  2. Substituting $(t, q) = (1/x, x^{m_1})$ into the Euler product for $F_{M'}(q, t)$ gives $\prod_{j=0}^{\infty} (1 - x^{m_1 M'_j - 1})^{-1} = \prod_{j=1}^{\infty} (1 - x^{M_j - 1})^{-1} = S_M(x)$, so the limiting value is $s_M(k)$ rather than $s_{M'}(n)$ or $s_{M'}(k)$.
- **Counterexamples (`SPartitions.lean`)**:
  - `sMaryCor_counterexample_var_n`: for $M = (1, 2, 2, \dots)$, $k = 1$, and $n = 3$ (satisfying $3 \ge \frac{1 \cdot 2}{2 - 1} = 2$), $a_2(2, 3) = 1 \ne 2 = s_2(3) = s_{M'}(3)$.
  - `sMaryCor_counterexample_tail_seq`: for $M_{232} = (1, 2, 3, 2, 2, \dots)$, $k = 1$, and $n = 2$ (satisfying $2 \ge 2$), $a_{M_{232}}(1, 2) = 1 \ne 0 = s_{M_{232}'}(1)$.
- **Repair (`SPartitions.lean`)**: Theorem `maryPartCount_sub_eq_sMaryPartCount` proves the sharp identity $a_M(n - k, n) = s_M(k)$ for all $M$, $k \in \mathbb{N}$, and $n \in \mathbb{N}$ with $k m_1 \le n (m_1 - 1)$, via `sMaryPartCount_eq_sum`.

### 3. Proof reduction in Corollary 5.5 (Section 5, lines 882–890)

- **Source statement and proof**: Corollary 5.5 states $b_M(n) \equiv \prod_{j=1}^k (a_j + 1) \pmod{\gcd(m_1, \dots, m_k)}$ for $n = a_0 + a_1 M_1 + \cdots + a_k M_k$, with proof *"Put $t \to 1$ in Theorem 5.3."*
- **Note**: While the corollary statement itself holds unconditionally (`maryPartTotal_modEq_prod`), Theorem 5.3 reduces modulo $g_k(t)$, whose value at $t = 1$ divides $\gcd(m_2, \dots, m_{k+1})$ rather than $\gcd(m_1, \dots, m_k)$.
- **Counterexample (`Congruences.lean`)**: Theorem `charModPoly_eval_one_not_dvd_seqGcd` exhibits $M = (1, 2, 2, 3, 2, \dots)$ and $k = 2$, where $\gcd(m_1, m_2) = 2$ does not divide $g_2(1)$ (which divides $\gcd(m_2, m_3) = 1$).
- **Repair (`Congruences.lean`)**: The sharper induction `dvd_maryPoly_sub_prod_of_forall_dvd` establishes the polynomial congruence using only the first $k - 1$ step moduli ($1 \le j \le k - 1$); evaluating at $t = 1$ yields divisibility by $\gcd(m_2, \dots, m_k)$, which is divisible by $\gcd(m_1, \dots, m_k)$, proving `maryPartTotal_modEq_prod`.

## Source & Attribution

- **Title**: *$M$-ary partition polynomials*
- **Author(s)**: Błażej Żmija
- **Copyright**: Copyright © 2024 Błażej Żmija (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.07477 (`arXiv:2403.07477v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All definitions, lemmas, propositions, theorems, and corollaries compiled in `M-ary_partition_polynomials_arxiv.tex` (plus the two automata diagrams in Section 3) are formalized in `Papers/arxiv_2403_07477/` under namespace `Papers.arxiv_2403_07477` with zero `sorry`s and using only **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- Open statements in the source paper — Conjecture 4.1 (`conjComplexRoots` in `ComplexRoots.lean`) and the general-modulus automaticity question in Section 6 (`problemMryPartCountModAutomatic` in `Mahler.lean`) — are formalized faithfully as named `Prop` definitions rather than axioms.
- Three statement or proof discrepancies identified in the source paper are documented with compiling Lean counterexamples and proved adjusted formulations in `## Formalization Notes`.
- Commented-out draft material in the `.tex` source (the Bessenrodt-Ono type inequality section, lines 1251–1360) is uncompiled and excluded from the formalization.

## Module Map

| Module | Contents | Source section |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2403_07477/Defs.lean) | `MarySeq`, $M$-ary partitions on `Nat.Partition`, counts $a_M(j, n)$ and $b_M(n)$, $p_M(n, t)$, $F_M(q, t)$, $m$-ary specialization | Sections 1, 3 |
| [`Basic.lean`](Papers/arxiv_2403_07477/Basic.lean) | Combinatorial recurrences, small-case formula, $\deg p_M(n, t) = n$, monicity | Sections 2, 3, 6 |
| [`GenFun.lean`](Papers/arxiv_2403_07477/GenFun.lean) | Functional equation $(1 - t q) F_M(q, t) = F_{M'}(q^{m_1}, t)$ and infinite Euler product for $F_M(q, t)$ | Sections 1, 2 |
| [`RationalRoots.lean`](Papers/arxiv_2403_07477/RationalRoots.lean) | Multiplicity of $0$ as a root, rational roots in $\{-1, 0\}$, exact formula for $p_m(n, -1) = e_m(n) - o_m(n)$ for even $m$ | Section 3 |
| [`EvenOddAutomatic.lean`](Papers/arxiv_2403_07477/EvenOddAutomatic.lean) | 4-element $m$-kernel, $m$-automaticity, explicit LSD and MSD `DFAO`s for even $m$; odd-$m$ identity, unboundedness, and sign | Section 3 |
| [`ComplexRoots.lean`](Papers/arxiv_2403_07477/ComplexRoots.lean) | Complex root conjecture `conjComplexRoots`, inductive norm bound, $\|t\| < 4^{1/m}$ and $\|t\| < 2$, reduced polynomials $\widetilde{p_m}(n, t)$ and $P_m(n, q)$ | Section 4 |
| [`MaryRepresentation.lean`](Papers/arxiv_2403_07477/MaryRepresentation.lean) | Canonical $M$-ary digit expansions and existence-uniqueness | Section 5 |
| [`Congruences.lean`](Papers/arxiv_2403_07477/Congruences.lean) | Polynomial congruences modulo $g_k(t)$ and $t^{2m-1}[m]_{t^{m-1}}$, integer congruences for $b_M(n)$ and $b_m(n)$, quantum-calculus corollary for $P_m(n, q)$ | Section 5 |
| [`Coefficients.lean`](Papers/arxiv_2403_07477/Coefficients.lean) | Digit-sum lower bound for $m^r n - 1$, infinitude of zeroes, power-multiple recurrence, explicit and uniform upper bounds for $a_m(k, n)$ | Section 6 |
| [`Mahler.lean`](Papers/arxiv_2403_07477/Mahler.lean) | Series $A_M(k, x)$ and $A_m(k, x)$, Christol's Theorem, repaired Mahler functional equation, prime-modulus $p$-automaticity, open question | Sections 1, 6 |
| [`NearDiag.lean`](Papers/arxiv_2403_07477/NearDiag.lean) | Series $G_k(x)$ and eventual stabilization sum formula for $a_M(n - k, n)$ | Section 6 |
| [`SPartitions.lean`](Papers/arxiv_2403_07477/SPartitions.lean) | $s_M$-partitions, Euler product for $S_M(x)$, corrected identity $a_M(n - k, n) = s_M(k)$, counterexamples to $s_{M'}(n)$ | Section 6 |
