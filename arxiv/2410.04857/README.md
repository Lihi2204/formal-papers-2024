# Multinomial Catalan Numbers and Lucas Analogues (`arXiv:2410.04857v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Joaquim Cera Da Conceição, *"Multinomial Catalan Numbers and Lucas
Analogues"* (`arXiv:2410.04857v1`, *J. Integer Sequences* **26** (2023), Article 23.9.7).

## Source & Attribution

- **Title**: *Multinomial Catalan Numbers and Lucas Analogues*
- **Author(s)**: Joaquim Cera Da Conceição
- **Copyright**: Copyright © 2024 Joaquim Cera Da Conceição (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.04857 (`arXiv:2410.04857v1`); J. Integer Sequences 26 (2023) Article 23.9.7
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, corollary, and conjecture in `arXiv:2410.04857v1` is formalized inside `namespace Papers.arxiv_2410_04857`, built on canonical shared Lucas-sequence and asymptotic-density foundations in `PaperLib`.

- **Proved under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):
  - Sections 1–3 (`Defs`, `Carries`, `MultinomialCatalan`): generalized binomial coefficients, parenthesized base-$p$ carries, generalized Kummer rule, carry counts on $p^j - 1$, finiteness and prime-power form of non-integer $C_l(n)$, and $C_l(n) \in \mathbb{Z}$ for all $n \ge l$ with maximality of $l - 1$ for prime $l$.
  - Sections 4–5 (`Lucasnomial`, `Consequences`): Lucasnomial coefficients, rank-of-appearance laws (Proposition 13), Kummer's rule for Lucasnomials and $l$-Lucasnomial valuation sum (Theorem 14 and Corollary 15), sharp valuation formulas for $\binom{(i+1)n}{n}_U$ (Lemmas 17–18), and all Section 5 consequences (Theorem 19, Ekhad's $l = 1$ theorem, Lemma 20, Proposition 21, Theorem 22, Lemma 23, and Lemma 24).
  - Table 3 integrality and low-order classifications (`TableCMultiCatalan`, `DyadicMultiCatalan`, `TableCIntegrality`, `LowOrderMultiCatalan`): Lemma 25 for every Table 3 pair and the full classifications of multi-Catalan $\Delta$-regular Lucas sequences at $l = 2$, $l = 3$, and $l = 4$ (including $U(\pm 2, 3)$ and $U(\pm 2, 5)$).
  - Asymptotic density-one theorems (`MultiCatalan`): unconditional density-one integrality for $l = 1$, for all multi-Catalan pairs, and for every Table 3 pair, alongside the elementary $6$-defective classification and sporadic verifications in `PaperLib.NumberTheory.LehmerSequence.BiluHanrotVoutierExt`.
- **Uses external literature pillar (`LucasSequence.biluHanrotVoutier_defective`)**:
  - `not_isDefective_of_gt_thirty` (Theorem 16), the $\rho_U(5) = 6$ sporadic reduction in `MultiCatalanSix` (Lemma 26), and the $l \ge 5$ ($l \ne 6$) classification in `MultiCatalan` (Theorem 27) invoke `LucasSequence.biluHanrotVoutier_defective` from `PaperLib.NumberTheory.LehmerSequence.BiluHanrotVoutierExt`, which encodes the Bilu–Hanrot–Voutier (2001) / Abouzaid (2006) classification of $n$-defective $\Delta$-regular Lucas sequences for $n \ge 5$, $n \ne 6$.
- **Open conjecture**:
  - `LucasnomialCatalanAlmostAllIntegralConjecture` formalizes Conjecture 28 as an explicit `Prop` definition without assuming it as an axiom.

Four minor discrepancies in `arXiv:2410.04857v1` (the Section 3 Remark 11 example `(l, n) = (3, 1)`, the `j = 0, p = 2` dyadic edge case in Lemmas 17–18, the omitted $l = 4$ multi-Catalan pairs $U(\pm 2, 3)$ and $U(\pm 2, 5)$ in Theorem 27(1) and Table 3, and two misprinted $(P, Q)$ entries in Table 2) are documented with compiling counterexamples and verified repairs in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents | Source coverage |
| :--- | :--- | :--- |
| [`Papers/arxiv_2410_04857.lean`](Papers/arxiv_2410_04857/) | Root export umbrella | All sections |
| [`Defs.lean`](Papers/arxiv_2410_04857/Defs.lean) | Generalized binomials, $C_l(n)$, carry trees, generalized Kummer rule | Section 1 (Equation (1), Theorem 2) |
| [`Carries.lean`](Papers/arxiv_2410_04857/Carries.lean) | $m$-fold carries of $p^j - 1$ and block superadditivity | Section 2 (Lemma 3–Lemma 7) |
| [`MultinomialCatalan.lean`](Papers/arxiv_2410_04857/MultinomialCatalan.lean) | Multinomial Catalan integrality, finiteness, and Theorem 1 / Corollary 12 | Introduction (Theorem 1) & Section 3 (Theorem 8–Corollary 12) |
| [`Lucasnomial.lean`](Papers/arxiv_2410_04857/Lucasnomial.lean) | Lucas factorials/binomials, rank laws, Lucasnomial Kummer rule, Lemmas 17–18 | Section 4 (Proposition 13–Lemma 18, excluding Theorem 16) |
| [`Consequences.lean`](Papers/arxiv_2410_04857/Consequences.lean) | Valuation bounds, non-integrality families, defectiveness criteria | Section 5 (Theorem 19–Lemma 24) |
| [`TableCMultiCatalan.lean`](Papers/arxiv_2410_04857/TableCMultiCatalan.lean) | Table 3 predicates, fast Lucas evaluator, and shared rank/valuation helpers | Appendix Table 3 & Section 6 helpers |
| [`DyadicMultiCatalan.lean`](Papers/arxiv_2410_04857/DyadicMultiCatalan.lean) | $l = 2\rho$ dyadic/triadic bounds and $U(\pm 2, 3), U(\pm 2, 5)$ at $l = 4$ | Section 6 (Lemma 25, Theorem 27 $l = 4$) |
| [`TableCIntegrality.lean`](Papers/arxiv_2410_04857/TableCIntegrality.lean) | Sharp integrality & exception characterization for all Table 3 pairs | Section 6 (Lemma 25) |
| [`LowOrderMultiCatalan.lean`](Papers/arxiv_2410_04857/LowOrderMultiCatalan.lean) | Complete classifications for $l = 2$, $l = 3$, and $l = 4$ | Section 6 (Theorem 27 cases (1)–(3)) |
| [`MultiCatalanSix.lean`](Papers/arxiv_2410_04857/MultiCatalanSix.lean) | Classification of $6$-multi-Catalan $\Delta$-regular Lucas sequences | Section 6 (Lemma 26) |
| [`MultiCatalan.lean`](Papers/arxiv_2410_04857/MultiCatalan.lean) | Theorem 16, all-$l$ Theorem 27, Conjecture 28, density-1 cases, witnesses | Section 4 (Theorem 16), Section 6 (Theorem 27, Conjecture 28) |

Shared prerequisites in `PaperLib`:
- `PaperLib.NumberTheory.LehmerSequence.RegularLucas`: non-degeneracy, regularity, $\Delta$-regularity, $n$-defectiveness, and strong divisibility of integer Lucas sequences.
- `PaperLib.NumberTheory.LehmerSequence.BiluHanrotVoutierExt`: elementary classifications for $n \in \{1, 2, 3, 4, 6\}$, sporadic verifications, and `LucasSequence.biluHanrotVoutier_defective`.
- `PaperLib.Probability.Exchangeability.AsymptoticDensity`: natural asymptotic density (`ProbabilityTheory.HasAsymptoticDensity`).

## Formalization Notes

All four items below concern compiled statements in `main.tex`
(`arXiv:2410.04857v1`) under the paper's standing assumptions. Each discrepancy is backed by a
compiling Lean 4 counterexample theorem on the canonical carriers and proved in repaired form.

### 1. Section 3 Remark 11: `(l, n) = (3, 1)` Non-Sufficiency Example (`main.tex`, lines 453–455)

- **Source statement**: After Theorem 10 (lines 437–444), Remark 11 illustrates
  non-sufficiency of the prime-power necessary form using $(l, n) = (3, 1)$, noting $C_3(1) = 3$.
- **Discrepancy**: In Theorem 10, the necessary condition requires
  $n = p^j - 1$ with $p^j \le l$ and $l \ne a p^{k j} - 1$ for all $k \ge 1$ and
  $a \in \llbracket 1, p - 1 \rrbracket$. For $n = 1$, $p^j - 1 = 1$ forces $p = 2$ and $j = 1$,
  for which $k = 2$ and $a = 1 \in \llbracket 1, p - 1 \rrbracket$ yield
  $a p^{k j} - 1 = 1 \cdot 2^2 - 1 = 3 = l$ (equivalently, $l + 1 = 4 = (100)_2$ has only one
  nonzero digit in base $n + 1 = 2$). Hence $(l, n) = (3, 1)$ does not satisfy the exclusion clause
  of Theorem 10.
- **Lean witness and repair (`Papers/arxiv_2410_04857/MultinomialCatalan.lean`)**:
  - Counterexample: `not_thm3_form_three_one` proves that no $(p, j)$ satisfies the Theorem 10 form
    at $(l, n) = (3, 1)$ (`multinomialCatalan_three_one` confirms $C_3(1) = 3$).
  - Repaired witness: `thm3_form_and_int_five_three` and `multinomialCatalan_five_three` verify
    that $(l, n) = (5, 3)$ ($p = 2, j = 2$) satisfies every hypothesis of Theorem 10 and Lemma 9
    ($3 = 2^2 - 1$, $2^2 \le 5$, $6 = (12)_4$ has two nonzero base-$4$ digits, and
    $5 \ne a \cdot 2^{2 k} - 1$ for all $k \ge 1$ and $1 \le a \le 3$) while
    $C_5(3) = 134008875 \in \mathbb{Z}$.

### 2. Section 4 Lemmas 17–18: `j = 0, p = 2` Dyadic Term (`main.tex`, lines 582–588, 619–634)

- **Source statement**: With $\delta = v_2((P^2 - 3 Q) / 2) \cdot [p = 2] \cdot [2 \nmid P]$ and
  $\delta_j = \delta \cdot [j > 0]$ (Proposition 13, lines 512–514), Lemmas 17
  and 18 state exact $p$-adic valuation formulas for $v_p\binom{(i+1)n}{n}_U$ at
  $n = \lambda \rho p^j - 1$ for all $j \ge 0$, placing $\delta_j$ on the right-hand side.
- **Discrepancy**: When $j = 0$, $p = 2$, $2 \nmid P$, and $\delta > 0$, a carry out of the units
  digit of $\lfloor n / \rho \rfloor + \lfloor i n / \rho \rfloor + [\mathcal{P}]$ (which adds
  $(\lambda - 1) + (\lambda i - 1) + 1$ for $i < \rho$ in Lemma 17, or
  $(\lambda - 1) + (\lambda i - 2) + 1$ for $\rho < i < 2 \rho$ in Lemma 18) occurs iff
  $2 \mid \Lambda_i$ (Lemma 17) or $2 \mid \Lambda_{i, 0}$ (Lemma 18), contributing $\delta$ rather
  than $\delta_0 = 0$.
- **Lean witness and repair (`Papers/arxiv_2410_04857/Lucasnomial.lean`)**:
  - Counterexamples: `lemma17_fib_j0_counterexample` ($U(1, -1), p = 2, \lambda = 1, j = 0,
    i = 2$: $v_2\binom{6}{2}_F = 3$ vs. $\delta_0$-formula value $2$) and
    `lemma18_fib_j0_counterexample` ($U(1, -1), p = 2, \lambda = 1, j = 0, i = 5$:
    $v_2\binom{12}{2}_F = 4$ vs. $\delta_0$-formula value $3$).
  - Sharp all-$j$ formulas: `padicValInt_lucasBinomInt_le_rank` and
    `padicValInt_lucasBinomInt_gt_rank_lt_two_rank` record the exact carry condition
    `if 0 < j ∨ ... then lucasDyadicDelta P Q p else 0`.
  - Conditional $\delta_j$ and lower-bound forms: `*_deltaAt` theorems isolate the exact extra
    hypothesis (`0 < j ∨ p ≠ 2 ∨ 2 ∣ P ∨ δ = 0`) under which the literal $\delta_j$ equality holds,
    and `le_padicValInt_lucasBinomInt_*` establish the unconditional `≥` inequalities used
    downstream for all $j \ge 0$.

### 3. Section 6 Theorem 27(1) and Table 3: Omitted `l = 4` Pairs (`main.tex`, lines 991–995, 1150)

- **Source statement**: Case (1) ($l = 4$) of Theorem 27 restricts $P$ to
  $\{\pm 1, \pm 2\}$, invokes $U_4 = U_2 (P^2 - 2 Q)$, and deduces from $v_3$-constraints that
  $P^2 - 2 Q \in \{\pm 1, \pm 3\}$, forcing $P = \pm 1$ and leaving only
  $(|P|, Q) \in \{(1, -1), (1, 2)\}$ in Table 3 (line 1150).
- **Discrepancy**: When $P = \pm 2$ and $Q$ is odd, $U_4 = P(P^2 - 2 Q)$ admits a factor of $2$ in
  $P^2 - 2 Q$ (with $\rho_U(2) = 2$ and $v_2(U_2) = 1 = v_2(P^2 - 2 Q)$), allowing
  $P^2 - 2 Q \in \{\pm 2, \pm 6\}$, i.e., $Q \in \{-1, 1, 3, 5\}$. Excluding the degenerate pair
  $(\pm 2, 1)$ ($\Delta = 0$) and $(\pm 2, -1)$ (which has $\rho_U(5) = 3$), the $\Delta$-regular
  pairs $U(\pm 2, 3)$ and $U(\pm 2, 5)$ yield integers $C_{U,4}(n) \in \mathbb{Z}$ for every
  $n \notin \{1, 3\}$ and are therefore $4$-multi-Catalan.
- **Lean witness and repair (`Papers/arxiv_2410_04857/{DyadicMultiCatalan,LowOrderMultiCatalan,MultiCatalan}.lean`)**:
  - Counterexamples: `lucasnomialCatalan_four_two_three_five_int_iff` proves
    $C_{U(\pm 2, Q), 4}(n) \in \mathbb{Z} \iff n \notin \{1, 3\}$ for $Q \in \{3, 5\}$, and
    `isMultiCatalan_two_three_four`, `isMultiCatalan_two_five_four`, and
    `theorem27_four_counterexample` exhibit both $\Delta$-regular $4$-multi-Catalan witnesses
    outside Table 3.
  - Repaired classifications: `isMultiCatalan_four_iff` and
    `isMultiCatalan_iff_isTableCMultiCatalan_or_four` classify all multi-Catalan $\Delta$-regular
    pairs as `IsTableCMultiCatalan l P Q ∨ (l = 4 ∧ P.natAbs = 2 ∧ (Q = 3 ∨ Q = 5))`.

### 4. Appendix Table 2: Misprinted `n = 5` Pairs (`main.tex`, lines 1120–1122)

- **Source statement**: Table 2 (lines 1120–1122) lists the last two $n = 5$
  candidate pairs as $(2, 55)$ with $(p, \rho_U(p)) = (17, 3)$ and $(2, 277)$ with
  $(p, \rho_U(p)) = (31, 3)$.
- **Discrepancy**: In Table 1 (line 1056), the last two $n = 5$ sporadic
  defective $\Delta$-regular Lucas pairs are $(12, 55)$ and $(12, 377)$, not $(2, 55)$ and
  $(2, 277)$. Moreover, $(2, 55)$ and $(2, 277)$ are not $5$-defective ($U_5(2, 55) = 2381$,
  $U_5(2, 277) = 73421$), and $31 \nmid U_3(2, 277) = -273$. For the actual Table 1 pairs,
  $U_4(12, 55) = 408 = 24 \cdot 17$ gives $\rho_{U(12, 55)}(17) = 4$ and
  $U_4(12, 377) = -7320 = -120 \cdot 61$ gives $\rho_{U(12, 377)}(61) = 4$.
- **Lean witness and repair (`Papers/arxiv_2410_04857/MultiCatalan.lean`)**:
  - `tableB_five_witness` verifies that $(2, 55)$ and $(2, 277)$ are not $5$-defective and
    $31 \nmid U_3(2, 277)$, while eliminating $(12, 55)$ and $(12, 377)$ at $l = 5$ using the
    verified rank witnesses $(17, 4)$ and $(61, 4)$ (combined with
    `isMultiCatalan_iff_isTableCMultiCatalan_or_four`).
