# Formalization of "$s$-Modular, $s$-congruent and $s$-duplicate partitions"

## Formalization Notes

Source: Mohammed L. Nadji and Moussa Ahmia, *"$s$-Modular, $s$-congruent and $s$-duplicate partitions"*, `arXiv:2408.13589v1`, `paper.tex` (standing assumption at `paper.tex:146`: $s$ is an even positive integer with $s \ge 4$).

Every discrepancy documented below is witnessed by a public theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv_2408_13589/`.

---

### 1. Theorem 10 (`paper.tex:1027–1036`) — Refuted for all even $s \ge 6$

### Source statement
Theorem 10 (`paper.tex:1027–1036`) claims that for every even $s \ge 4$,
$$
\sum_{n, r, l \ge 0} D_s(n, r, l)\, z^r b^l q^n
= 1 + \sum_{k \ge 1} A_k(q) \left\{
  z^k q^{s k^2 / 2} (-z b q^{s(k-1)/2 + 1}; q)_{s/2 - 1} (-b q^{s(k-1)/2 + 1}; q)_{s/2 - 1}
  + (1 - z q^{sk/2})(1 - q^{sk/2}) \sum_{i=1}^{s/2 - 1} b z^k q^{s k^2 / 2 - i}
\right\},
$$
where
$$
A_k(q) = \frac{(-zbq, \dots, -zbq^{s/2-1}; q^{s/2})_{k-1} (-bq, \dots, -bq^{s/2-1}; q^{s/2})_{k-1}}{(z q^{s/2}; q^{s/2})_k (q^{s/2}; q^{s/2})_k}.
$$

### Note
- At $s = 4$, the identity reduces to Alladi's expansion (Equation (7), `paper.tex:255`) and holds (`Papers.arxiv_2408_13589.thm_10_podgen_four`, `Papers.arxiv_2408_13589.thm_10_podgen_four_tsum`).
- For every even $s \ge 6$, the stated right-hand side disagrees with the trivariate generating series $\prod_{n \ge 1} \frac{1 + zbq^n}{(1 + zbq^{sn/2})(1 - zq^{sn/2})}$ already at degree $q^3$ under $z = b = 1$:
  - Left-hand side at $q^3$ ($z = b = 1$): $D_s(3) = 2$, realized by the two $s$-duplicate partitions $(3)$ and $(2, 1)$ (since $s/2 \ge 3$, neither $1$ nor $2$ can repeat, while $(3)$ and $(2, 1)$ are both distinct-part partitions).
  - Right-hand side at $q^3$ ($z = b = 1$): all $k \ge 2$ terms have minimum $q$-degree $\ge 2s - (s/2 - 1) \ge 10 > 3$. For $k = 1$, the factor $(1 - zq^{s/2})(1 - q^{s/2})$ cancels the denominator of $A_1(q)$, so the $k = 1$ contribution up to $q^{s/2}$ is $z q^{s/2} \cdot (1 + O(q)) + \sum_{i=1}^{s/2 - 1} b z q^{s/2 - i}$. Thus at $z = b = 1$, the $q^3$ coefficient is $1$ both for $s = 6$ (from the first term $q^3$) and for all even $s \ge 8$ (from the $i = s/2 - 3$ term in the sum), giving $2 \neq 1$.
- **Source of the gap in the proof (`paper.tex:1039, 1092`)**: When an $s/2$-modular Ferrers diagram has a $k \times k$ Durfee square whose bottom-right box carries an entry $i \in \{1, \dots, s/2 - 1\}$, the proof asserts that the subpartition $\lambda^b$ below the Durfee square has parts $\le s(k - 1)/2$. For $k = 1$ and $s \ge 6$ this would force $\lambda^b = \emptyset$, overlooking valid diagrams such as $(2, 1)$ (row 1 is $[2]$, row 2 is $[1]$, which has a $1 \times 1$ Durfee square with entry $i = 2 \le s/2 - 1$ and a non-empty part $1 < 2$ below it).

### Formal verification
- `Papers.arxiv_2408_13589.thm_10_podgen_coeff_three_ne`: proves `(sDuplicateTrivariateSeriesEval11 ℤ s).coeff 3 ≠ (podgenLiteralRHSEval11 ℤ s).coeff 3` (`2 ≠ 1`) for every even $s \ge 6$.
- `Papers.arxiv_2408_13589.thm_10_podgen_disproof`: refutes the universal $z = b = 1$ equality over all even $s \ge 4$.
- `Papers.arxiv_2408_13589.thm_10_podgen_bivariate_disproof`: refutes the full trivariate equality in `(MvPolynomial (Fin 2) ℤ)⟦X⟧` over all even $s \ge 4$.
- `Papers.arxiv_2408_13589.thm_10_standing_nonvacuity`: witnesses joint satisfiability of the standing assumptions ($s = 6$, $p = (2, 1) \in \mathbb{D}_6(3)$) together with the strict coefficient disagreement at $q^3$.
- `Papers.arxiv_2408_13589.thm_10_podgen_four`: proves Theorem 10 in the valid $s = 4$ case.
- Minor typographical notes near Theorem 10: `paper.tex:1025` describes the exponent of $b$ as "the number of distinct parts", whereas the product at `paper.tex:1023` tracks parts indivisible by $s/2$; in the $s = 4$ example (`paper.tex:1126–1135`), $(-bq^2; q)_{k-1}$ and $(-zq^2; q^2)_k$ are printed in place of $(-bq; q^2)_{k-1}$ and $(zq^2; q^2)_k$.

---

### 2. Theorem 16 (`paper.tex:1322–1337`) — Repaired

### Source statement
Theorem 16 (`paper.tex:1324`) states that the generating function for $s$-modular overpartitions $\overline{M}_s(n)$ is
$$
\sum_{n \ge 0} \overline{M}_s(n) q^n
= \frac{(-2q; q)_\infty (-q^s; q^s)_\infty}{(q^s; q^s)_\infty}
= \frac{(-2q; q)_\infty (q^{2s}; q^{2s})_\infty}{(q^s; q^s)_\infty^2}.
$$

### Discrepancy and repair
For each part size $a \ge 1$, the allowed multiplicities in an $s$-modular overpartition are $m = 0$ (contributing $1$, since $a$ is absent and cannot be overlined) and $m \ge 1$ with $m \equiv 0, 1 \pmod{s}$ (each contributing $2$, because the first occurrence of $a$ may or may not be overlined). Thus the per-part factor is
$$
1 + \sum_{k \ge 0} 2 q^{(sk + 1)a} + \sum_{k \ge 1} 2 q^{ska}
= 1 + \frac{2q^a + 2q^{sa}}{1 - q^{sa}}
= \frac{1 + 2q^a + q^{sa}}{1 - q^{sa}}.
$$
By contrast, the product printed at `paper.tex:1324` multiplies $(1 + 2q^a)$ by $(1 + q^{sa})/(1 - q^{sa})$, giving $(1 + 2q^a + q^{sa} + 2q^{(s+1)a})/(1 - q^{sa})$ and overcounting by $+2$ at $q^{s+1}$ (representing invalid double-overlining of the part $1$ in $1^{s+1}$). For example, at $s = 4, n = 5$, $\overline{M}_4(5) = 12$ whereas the literal formula yields $14$.

### Formal verification
- `Papers.arxiv_2408_13589.thmovermodular_literal_disproof`: proves that for every $s \ge 2$ (in particular every even $s \ge 4$), the $q^{s+1}$ coefficient of the literal product equals $\overline{M}_s(s + 1) + 2 \neq \overline{M}_s(s + 1)$.
- `Papers.arxiv_2408_13589.thmovermodular_literal_disproof_four_five`: concrete counterexample at $s = 4, n = 5$ ($14 \neq 12 = \overline{M}_4(5)$).
- `Papers.arxiv_2408_13589.thmovermodular_repaired` and `Papers.arxiv_2408_13589.thmovermodular_repaired_tprod`: prove the sharp repaired generating function $\sum_{n \ge 0} \overline{M}_s(n) q^n = \prod_{n \ge 1} \frac{1 + 2q^n + q^{sn}}{1 - q^{sn}}$ for all $s \ge 2$.

---

### 3. Theorem 5 (`paper.tex:358–578`) — Combinatorial Proof Maps Repaired

### Source statement
Theorem 5 (`paper.tex:343`) asserts $M_s(n) = C_s(n) = D_s(n)$ for all $n \ge 0$ (and all even $s \ge 4$). The generating-function proof (`paper.tex:349–354`) and the theorem statement itself are completely sound and are formalized in `Papers.arxiv_2408_13589.sModularCount_eq_sCongruentCount_eq_sDuplicateCount`.

### Discrepancies in the literal combinatorial maps and repair
The explicit part-by-part maps $f$, $g^{-1}$ ($s \ge 8$), $h$, $h^{-1}$, and $w$ written in `paper.tex:358–578` exhibit collisions or domain failures as literally stated:
1. **Map $f$ (`paper.tex:360–370`)**: For every even $s \ge 4$ (including every $s = 2^p \ge 4$), the distinct partitions $(s^s, 2^s)$ and $((s + 2)^s)$ in $\mathbb{M}_s(s^2 + 2s)$ both map to $(s^{s+2})$ (`Papers.arxiv_2408_13589.literalF_not_injective`, `literalF_not_injective_pow_two`, `literalF_not_injective_four_twentyfour`).
2. **Map $g^{-1}$ (`paper.tex:464–471`)**: For every $s = 2^p \ge 8$, the partition $((s/2)^6) \in \mathbb{D}_s(3s)$ has multiplicity $u = 6 \not\equiv 0, 1 \pmod{s}$, yet neither $n = 2$ nor $n = 4$ satisfies $6 - n \equiv 0, 1 \pmod{s}$ (`Papers.arxiv_2408_13589.literalGInv_fails_six_on_half`).
3. **Maps $h$ and $h^{-1}$ (`paper.tex:489–531`)**: At $s = 6$, $h$ collides on $(6^6)$ and $(2^{18})$ in $\mathbb{M}_6(36)$, mapping both to $(18^2)$ (`Papers.arxiv_2408_13589.literalH_not_injective_six_thirtysix`). The literal map $h^{-1}$ sends $(30, 5^6) \in \mathbb{C}_6(60)$ to $(30^2) \notin \mathbb{M}_6(60)$ (`Papers.arxiv_2408_13589.literalHInv_not_mem_six_sixty`) and fails to be a right inverse on $(5^6) \in \mathbb{C}_6(30)$, where $h(h^{-1}(5^6)) = (30) \neq (5^6)$ (`Papers.arxiv_2408_13589.literalHInv_not_right_inv_six_thirty`).
4. **Map $w$ (`paper.tex:543–553`)**: Because $w$ leaves multiples of $s/2$ unchanged even when $u_i > 1$, at $s = 6, n = 18$ both $(3^6)$ and $(1^{18})$ in $\mathbb{M}_6(18)$ map to $(3^6)$ (`Papers.arxiv_2408_13589.literalW_not_injective_six_eighteen`), contradicting Table 3 (`paper.tex:655`), which pairs $(3^6) \leftrightarrow (9^2)$ (`Papers.arxiv_2408_13589.literalW_three_pow_six_ne`).

### Repaired constructive bijections
- `Papers.arxiv_2408_13589.sModularEquivSDuplicate`: constructive bijection $\mathbb{M}_s(n) \simeq \mathbb{D}_s(n)$ for all even $s \ge 4$ via the uniform rule $a^{sq + r} \mapsto (sa/2)^{2q} \cup \{a^r\}$ ($r \in \{0, 1\}$), reproducing Table 3 (`sModularEquivSDuplicate_table3_row`, mapping $(3^6) \mapsto (9^2)$).
- `Papers.arxiv_2408_13589.sModularEquivSDuplicateFour`: constructive Glaisher-style bijection $\mathbb{M}_4(n) \simeq \mathbb{D}_4(n)$ matching the paper's $g / g^{-1}$ construction at $s = 4$ and reproducing Table 1 (`sModularEquivSDuplicateFour_table1_row`).

---

### 4. Example 5 (`paper.tex:934`) — Typographical slip in the $s = 8$ Recurrence

### Source statement
In Example 5 (`paper.tex:934`), the $s = 8$ specialization of Theorem 8 (distinct from Theorem 4, which shares the same LaTeX label in `paper.tex`; `paper.tex:892`) prints its first term as $D_8(n - 4k, k - 1)$ instead of $D_8(n - 4, k - 1)$.

### Discrepancy and repair
With $s = 8$, Theorem 8 gives $D_8(n - s/2, k - 1) = D_8(n - 4, k - 1)$. Substituting the printed $D_8(n - 4k, k - 1)$ fails at $(n, k) = (5, 2)$, where $D_8(5, 2) = 2$ (from $(4, 1)$ and $(3, 2)$) while the printed right-hand side evaluates to $1$.
- Counterexample: `Papers.arxiv_2408_13589.sDuplicateCountLen_eight_paper_typo_counterexample`.
- Repaired specialization: `Papers.arxiv_2408_13589.sDuplicateCountLen_eight_recurrence`.

---

### Note on Example 9 (`paper.tex:1258–1262`)

In the worked listing of $\mathbb{E}_6^3(14)$ (`paper.tex:1260`), the partition $(11, 3)$ is printed in place of $(11, 1^3)$; the part $3 \equiv 3 \pmod{18}$ is excluded by Definition 5 (`paper.tex:1222`). The stated count $E_6^3(14) = 13$ is correct and is verified in `Papers.arxiv_2408_13589.example_eSetCount_6_3_14`.

## Source & Attribution

- **Title**: *$s$-Modular, $s$-congruent and $s$-duplicate partitions*
- **Author(s)**: Mohammed L. Nadji, Moussa Ahmia
- **Copyright**: Copyright © 2024 Mohammed L. Nadji, Moussa Ahmia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.13589v1 (`arXiv:2408.13589v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the sound definitions, generating-function identities, bijections, recurrence relations, Göllnitz–Gordon specializations, and overpartition analogues of `arXiv:2408.13589v1` — together with a formal refutation of Theorem 10 for even $s \ge 6$ — under **standard Lean axioms** only (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no external megatheorems.

- **Sound theorems and corollaries formalized in full**: Definitions 1–5, Theorems 1–9, Theorems 11–15, Theorems 17–18, Corollary 1, Corollary 2, Sylvester's and Alladi's identities, and worked numerical witnesses.
- **Not valid as stated key result formally refuted**: **Theorem 10** (`paper.tex:1027`) holds at $s = 4$ (proved in `Papers.arxiv_2408_13589.thm_10_podgen_four`) but is false for every even $s \ge 6$, as formally disproved under standard Lean axioms in `Papers.arxiv_2408_13589.TrivariateDuplicate`; see **Refuted Key Results** below and `## Formalization Notes`.
- **Repaired discrepancies**: The literal combinatorial proof maps in Theorem 5 (`paper.tex:358–578`), the $s = 8$ recurrence specialization in Example 5 (`paper.tex:934`), and the $s$-modular overpartition generating function in Theorem 16 (`paper.tex:1322`) are accompanied by formal counterexamples and verified repairs; see `## Formalization Notes`.

## Refuted Key Results

- **Theorem 10 (`paper.tex:1027`, `arXiv:2408.13589v1`)**: formally refuted for every even $s \ge 6$ under standard Lean axioms by `Papers.arxiv_2408_13589.thm_10_podgen_bivariate_disproof` (full trivariate series in `(MvPolynomial (Fin 2) ℤ)⟦X⟧`), `Papers.arxiv_2408_13589.thm_10_podgen_disproof` (specialization at $z = b = 1$ in `ℤ⟦X⟧`), and `Papers.arxiv_2408_13589.thm_10_podgen_coeff_three_ne` ($q^3$ coefficient $D_s(3) = 2 \neq 1$), with standing-hypotheses non-vacuity witness `Papers.arxiv_2408_13589.thm_10_standing_nonvacuity` (see `## Formalization Notes`). Downstream results not formalized (depend on refuted Theorem 10): None — no subsequent compiled theorem, proposition, or corollary in `arXiv:2408.13589v1` depends on Theorem 10 for $s \ge 6$; the sole downstream example (`paper.tex:1124–1137`) specializes to $s = 4$, where Theorem 10 holds and is formally proved (`Papers.arxiv_2408_13589.thm_10_podgen_four`).

## Module Overview

All paper-specific declarations live in `namespace Papers.arxiv_2408_13589` and are exported by `Papers/arxiv-2408.13589.lean`:

| Module | Paper Coverage (`paper.tex`) |
|:--- |:--- |
| `Papers.arxiv_2408_13589.Defs` | Definitions 1–5, negative-index conventions, length-refined counts $M_s(n,k)$, $C_s(n,k)$, $D_s(n,k)$, least-part dissections $C_s^\ell(n,k)$, trivariate counts $D_s(n,r,l)$, $C_s^t(n)$, $E_s^t(n)$, and overpartition analogues $\overline{M}_s(n)$, $\overline{C}_s(n)$, $\overline{D}_s(n)$. |
| `Papers.arxiv_2408_13589.GeneratingFunctions` | Theorems 2–5 (generating functions and equinumerosity $M_s(n) = C_s(n) = D_s(n)$), constructive bijections (`sModularEquivSDuplicate`, `sModularEquivSDuplicateFour`), and counterexamples to the literal proof maps $f$, $g^{-1}$ ($s \ge 8$), $h$, $h^{-1}$, and $w$. |
| `Papers.arxiv_2408_13589.Recurrences` | Theorems 6–9 (recurrences for $M_s(n,k)$, $C_s(n,k)$, $D_s(n,k)$, and triangular recurrence for $C_4(n)$), Example 5 ($s = 4$ and repaired $s = 8$ recurrences with typo counterexample), Theorem 11 (generating function of $D_4(n,2)$), and Corollary 1 ($D_4(n,2) = D_4(n-4,2) + 2$ for $n \ge 7$). |
| `Papers.arxiv_2408_13589.TrivariateDuplicate` | Sylvester's identity (Equation (4)), Alladi's Theorem 1 and series expansion (Equation (7)), trivariate product generating function for $D_s(n,r,l)$, verification of Theorem 10 at $s = 4$, and standard-Lean-axioms refutation of Theorem 10 for all even $s \ge 6$. |
| `Papers.arxiv_2408_13589.GollnitzGordon` | Generating function (Equation (16)) for $C_s^t(n)$, Theorem 12 (combinatorial and $q$-series sum-product Göllnitz–Gordon identities for $a \in \{1, 3\}$), Theorem 13 (Andrews's generalized Göllnitz–Gordon theorem), Theorems 14–15 (generating function of $E_s^t(n)$ and $C_s^t(n) = E_s^t(n)$), Corollary 2 ($C_4^t(n) = V_{t,(t+1)/2}(n) = W_{t,(t+1)/2}(n)$ for odd $t \ge 3$ and Ramanujan theta quotients $\psi(-q^t)/\psi(-q)$ at $t = 3, 5$), and Table 12 witness. |
| `Papers.arxiv_2408_13589.Overpartitions` | Disproof and adjusted formulation of Theorem 16 ($\overline{M}_s(n)$) together with Theorems 17–18 ($\overline{C}_s(n)$ and $\overline{D}_s(n)$). |

### Supporting Shared Foundations

Andrews's (1967) generalization of the Göllnitz–Gordon partition theorem (cited as Theorem 13 in the paper) is proved unconditionally under standard Lean axioms in two reusable `PaperLib` modules:

- `PaperLib.NumberTheory.QSeries.GollnitzGordonBivariate`: bivariate generating series $H_{k,i}(x,q)$ and $J_{k,i}(x,q)$ in `(Polynomial R)⟦X⟧`, specialization at $x = 0$ and $x = 1$, and Andrews's coupled $q$-difference recurrences.
- `PaperLib.NumberTheory.QSeries.AndrewsGollnitzGordon`: congruence-restricted partitions $V_{k,i}(n)$, difference-condition partitions $W_{k,i}(n)$, length-preserving bijective recurrences, and the identity $V_{k,i}(n) = W_{k,i}(n)$ for all $1 \le i \le k$.
