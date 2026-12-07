# Additive and Subtractive Bases of $\mathbb{Z}_m$ in Average

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three minor statement and proof discrepancies observed while formalizing the compiled LaTeX source `main.tex` (`arXiv:2407.02344v2`, dated `2024-07-02`) of Guangping Liang, Yu Zhang, and Haode Zuo, *Additive and subtractive bases of $\mathbb{Z}_m$ in average*. Each discrepancy below has a machine-checked counterexample on genuine `ZMod`, `ℕ`, and `ℝ` carriers satisfying all standing assumptions of the paper, together with the amended statement in `Papers/arxiv-2407.02344/Errata.lean`.

---

### 1. Ambient Domain in the Displayed Definitions of $\sigma_A(n)$ and $\delta_A(n)$ (`Section 1`, lines 125 and 152)

- **Compiled source location (`arXiv:2407.02344v2`)**: `main.tex`, Section 1, displayed equations on line 125 and line 152.
- **Note**:
  Lines 125 and 152 write
  $$
  \sigma_A(n) = \#\{(x, y) : n = x + y,\; x, y \in \mathbb{Z}_m\}, \qquad
  \delta_A(n) = \#\{(x, y) : n = x - y,\; x, y \in \mathbb{Z}_m\},
  $$
  ranging over $x, y \in \mathbb{Z}_m$ rather than $x, y \in A$. Literally read, both counts equal $m$ identically for every $n \in \mathbb{Z}_m$ and every $A \subseteq \mathbb{Z}_m$, so their sums over $\mathbb{Z}_m$ equal $m^2$ rather than $|A|^2$ whenever $A \subsetneq \mathbb{Z}_m$ (contradicting Lemma 2.3 at line 211 and Lemma 3.2 at line 388). By contrast, the Abstract (line 101) writes $x, y \in A$ for $\sigma_A(n)$, and the proofs of Lemma 2.3 (line 218) and Lemma 3.2 (line 395) sum over $a_1, a_2 \in A$.
- **Lean counterexamples**:
  `Papers.arxiv_2407_02344.erratum_sec1_literal_repCount_counterexample` (with $m = 3$ and $A = \{0, 1\}$, an additive and subtractive basis of $\mathbb{Z}_3$ having literal sum $9 \neq 4 = |A|^2$), together with the general proper-subset separations `Papers.arxiv_2407_02344.literalAddRepCount_sum_ne_card_sq_of_ssubset` and `Papers.arxiv_2407_02344.literalDiffRepCount_sum_ne_card_sq_of_ssubset` (`Papers/arxiv-2407.02344/Errata.lean`).
- **Formalized statement**:
  The formalization defines $\sigma_A(n)$ via `A.addConvolution A n` (equivalently `Set.addRepCount (A : Set (ZMod m)) (A : Set (ZMod m)) n`) and $\delta_A(n)$ via `A.addDiffCount A n`, quantifying over $x, y \in A$; under these intended definitions, `Papers.arxiv_2407_02344.sum_addConvolution_self_eq_card_sq` and `Papers.arxiv_2407_02344.sum_addDiffCount_self_eq_card_sq` (`Papers/arxiv-2407.02344/Defs.lean`) hold unconditionally.

---

### 2. Modulus and Congruence Cases in the Subtractive Covering Proof (`Section 3`, proof of Lemma 3.3, lines 438 and 444)

- **Compiled source location (`arXiv:2407.02344v2`)**: `main.tex`, Section 3, proof of Lemma 3.3 (lines 436–448, especially lines 438 and 444).
- **Note**:
  In the second case $p^2 + p + 1 \le n \le m - 1$, where $m = (p^2 + p + 1) + r$ and $0 < n - r \le p^2 + p$, line 438 states that there exist $\widetilde{a_1}, \widetilde{a_2} \in A$ such that
  $$
  n - r \equiv \widetilde{a_1} - \widetilde{a_2} \pmod{m},
  $$
  using modulus $m$ rather than modulus $p^2 + p + 1$. Because $A \subseteq \mathbb{Z}_{p^2 + p + 1}$ is only assumed to be a subtractive basis modulo $p^2 + p + 1$, the congruence holds modulo $p^2 + p + 1$ but need not hold modulo $m$. For example, taking $p = 2$ ($p^2 + p + 1 = 7$), $\varepsilon = 3/4$, $m = 10$ ($r = 3$, satisfying $(2 - \varepsilon) \cdot 7 = 8.75 < 10 < 14$), the Singer basis $A = \{0, 1, 3\} \subseteq \mathbb{Z}_7$, and $n = 9 \in [7, 9]$, we have $n - r = 6$, whereas the pairwise differences $a_1 - a_2$ ($a_1, a_2 \in \{0, 1, 3\}$) take values in $\{-3, -2, -1, 0, 1, 2, 3\}$, none congruent to $6 \pmod{10}$. In addition, at line 444, when $n - r = \widetilde{a_1} - \widetilde{a_2}$, the text writes $n - r \equiv \widetilde{a_1} - \widetilde{a_2} \pmod{m}$ instead of moving $r$ to the right-hand side to obtain the representation $n \equiv (\widetilde{a_1} + r) - \widetilde{a_2} \pmod{m}$ in $B = A \cup \{a + r : a \in A\}$.
- **Lean counterexample**:
  `Papers.arxiv_2407_02344.erratum_lem3_3_congruence_counterexample` (`Papers/arxiv-2407.02344/Errata.lean`), together with `Papers.arxiv_2407_02344.lem3_3_first_branch_necessary` (for $p = 2, m = 12, n = 7$, showing the shifted $(\widetilde{a_1} + r) - \widetilde{a_2}$ branch is genuinely needed).
- **Formalized statement**:
  `Papers.arxiv_2407_02344.lem3_3_congruence_repaired` and `Papers.arxiv_2407_02344.lem3_3_repaired` (`Papers/arxiv-2407.02344/Errata.lean`, and `Papers.arxiv_2407_02344.exists_subBasis_card_le_two_mul` in `Papers/arxiv-2407.02344/SubtractiveBases.lean`), invoking the congruence modulo $p^2 + p + 1$ and deducing the two exact modulo-$m$ branches $n \equiv (\widetilde{a_1} + r) - \widetilde{a_2} \pmod{m}$ or $n \equiv \widetilde{a_1} - \widetilde{a_2} \pmod{m}$.

---

### 3. Denominator Sign in the Asymptotic Subtractive Bound (`Section 3`, proof of Theorem 1.2, lines 479 and 483)

- **Compiled source location (`arXiv:2407.02344v2`)**: `main.tex`, Section 3, proof of Theorem 1.2, displayed inequalities at lines 479 and 483.
- **Note**:
  Line 479 asserts for sufficiently large $m$ (hence sufficiently large prime $p$) that
  $$
  \frac{|B|^2}{m} \le \frac{4(p+1)^2}{(2 - \varepsilon)(p^2 + p + 1)} \le \frac{4}{2 - \varepsilon/2},
  $$
  and line 483 concludes $\limsup_{m \to \infty} g_m \le \frac{4}{2 - \varepsilon/2}$. Since $0 < \varepsilon < 2$ implies $2 - \varepsilon < 2 - \varepsilon/2$ and $(p + 1)^2 > p^2 + p + 1$ for every $p > 0$, the strict reverse inequality
  $$
  \frac{4}{2 - \varepsilon/2} < \frac{4}{2 - \varepsilon} < \frac{4(p+1)^2}{(2 - \varepsilon)(p^2 + p + 1)}
  $$
  holds for every $0 < \varepsilon < 2$ and every $p > 0$ (indeed, the middle expression converges to $\frac{4}{2 - \varepsilon} > \frac{4}{2 - \varepsilon/2}$ as $p \to \infty$). The intended upper bound is $\frac{4}{2 - 2\varepsilon}$ (writing $2 - \varepsilon/2$ instead of $2 - 2\varepsilon$).
- **Lean counterexample**:
  `Papers.arxiv_2407_02344.erratum_thm2_ineq_false_real` and `Papers.arxiv_2407_02344.erratum_thm2_ineq_counterexample` (`Papers/arxiv-2407.02344/Errata.lean`), showing the strict reverse inequality for every $0 < \varepsilon < 2$ and arbitrarily large primes $p$.
- **Formalized statement**:
  `Papers.arxiv_2407_02344.erratum_thm2_ineq_repaired` (`Papers/arxiv-2407.02344/Errata.lean`), proving for every $0 < \varepsilon < 1$ and $p \ge 2/\varepsilon$ that
  $$
  \frac{4(p+1)^2}{(2 - \varepsilon)(p^2 + p + 1)} \le \frac{4}{2 - 2\varepsilon},
  $$
  which converges to $2$ as $\varepsilon \to 0^+$ and yields Theorem 1.2 (`Papers.arxiv_2407_02344.limsup_minAvgDiffRepSeq_le` in `Papers/arxiv-2407.02344/SubtractiveBases.lean`).

---

### Formalization Scope Notes (Standard Conventions, Not Source Discrepancies)

* **Nontriviality convention in the background Prime Power Conjecture (`Section 1`, line 173)**: The classical Prime Power Conjecture recalled for historical motivation implicitly restricts to nontrivial planar cyclic difference sets ($m > 3$, or equivalently $|A| \ge 3$), excluding the degenerate cases $m = 1$ ($A = \{0\}$) and $m = 3$ ($A = \{0, 1\}$), which satisfy $\delta_A(n) = 1$ for all nonzero $n \in \mathbb{Z}_m$ with projective parameter $q \in \{0, 1\}$ rather than a prime power $p^\alpha$.
* **Small-$\varepsilon$ convention in Lemma 2.5 and Lemma 3.3 (lines 299–302 and 403–410)**: Both proofs set $r = m_2 - m_1 > 0$ (respectively $r = m - (p^2 + p + 1) > 0$), following the stated assumption that $\varepsilon > 0$ is *"an arbitrarily small number"* ($0 < \varepsilon \le 1$). In Lean, `Papers.arxiv_2407_02344.exists_addBasis_card_le_two_mul` and `Papers.arxiv_2407_02344.exists_subBasis_card_le_two_mul` omit the lower-bound hypothesis altogether and handle $m_2 \le m_1$ (respectively $m \le p^2 + p + 1$) directly via Euclidean grid bases.

## Source & Attribution

- **Title**: *Additive and subtractive bases of $\mathbb{Z}_m$ in average*
- **Authors**: Guangping Liang, Yu Zhang, and Haode Zuo
- **Copyright**: Copyright © 2024 the authors (Guangping Liang, Yu Zhang, and Haode Zuo)
- **Source**: [https://arxiv.org/abs/2407.02344](https://arxiv.org/abs/2407.02344) (`arXiv:2407.02344v2`, dated `2024-07-02`; compiled LaTeX source at `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original paper and this adapted formalization are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2407.02344.lean`, `Papers/arxiv-2407.02344/*.lean`) and companion documents (`README.md`) are an AI-generated formalization adapted from the source preprint, translating the definitions, lemmas, theorems, and proofs into Lean 4 (with generalized doubling/covering bounds noted below and three minor statement discrepancies documented with repairs in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Top-level Lean module**: `Papers.arxiv_2407_02344` (`Papers/arxiv-2407.02344.lean`)

## Mathematical Scope

This directory contains a complete, `sorry`-free formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the compiled preprint `arXiv:2407.02344v2` (`Abstract` and `Sections 1–3`, lines 75–531 of `main.tex`). All theorems are proved unconditionally without `megatheorem`s or unproven conjecture hypotheses. Shared prerequisites—the modular Ruzsa number $R_m$, finite-group difference counts, Singer's perfect difference sets, and the Prime Number Theorem—are imported from existing `PaperLib` modules (`PaperLib.Combinatorics.Additive.RuzsaNumber`, `PaperLib.Combinatorics.DifferenceSet.Defs`, `PaperLib.Combinatorics.DifferenceSet.Singer`, and `PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes`).

Two covering lemmas in the paper (Lemma 2.5 and Lemma 3.3) are stated in the formalization in a strictly generalized form (`Papers.arxiv_2407_02344.exists_addBasis_card_le_two_mul` and `Papers.arxiv_2407_02344.exists_subBasis_card_le_two_mul`): the unused parameters $\varepsilon > 0$, $(2 - \varepsilon) m_1 < m_2$ (respectively $(2 - \varepsilon)(p^2 + p + 1) < m$), and primality of $p$ in the covering step are dropped, with the cases $m_2 \le m_1$ and $m \le p^2 + p + 1$ handled directly via Euclidean grid bases (`Papers.arxiv_2407_02344.exists_addBasis_card_le_two_mul_sqrt` and `Papers.arxiv_2407_02344.exists_subBasis_card_le_two_mul_sqrt`).

## Main Results

1. **Foundations, Grid Bounds, and Asymptotic Lower Bound (`Defs.lean`)**:
   - Representation counts $\sigma_A(n)$ (`Finset.addConvolution` / `Set.addRepCount`) and $\delta_A(n)$ (`Finset.addDiffCount`), additive and subtractive basis families $\mathcal{H}_m$ (`Papers.arxiv_2407_02344.addBasisFinsets`) and $\mathcal{K}_m$ (`Papers.arxiv_2407_02344.subBasisFinsets`), and minimal mean values $\ell_m$ (`Papers.arxiv_2407_02344.minAvgAddRep`, sequence `Papers.arxiv_2407_02344.minAvgAddRepSeq`) and $g_m$ (`Papers.arxiv_2407_02344.minAvgDiffRep`, sequence `Papers.arxiv_2407_02344.minAvgDiffRepSeq`).
   - Total representation identities (Lemma 2.3, Lemma 3.2): $\sum_{n \in \mathbb{Z}_m} \sigma_A(n) = |A|^2$ (`Papers.arxiv_2407_02344.sum_addConvolution_self_eq_card_sq`) and $\sum_{n \in \mathbb{Z}_m} \delta_A(n) = |A|^2$ (`Papers.arxiv_2407_02344.sum_addDiffCount_self_eq_card_sq`).
   - Comparison $\ell_m \le R_m$ (`Papers.arxiv_2407_02344.minAvgAddRep_le_ruzsaNumber`), uniform Euclidean grid upper bounds $\ell_m \le 16$ and $g_m \le 16$ (`Papers.arxiv_2407_02344.minAvgAddRep_le_sixteen`, `Papers.arxiv_2407_02344.minAvgDiffRep_le_sixteen`), the Sándor–Yang / Ding–Zhao lower bound $\liminf_{m \to \infty} \ell_m \ge 2$ (`Papers.arxiv_2407_02344.two_sub_le_minAvgAddRep`, `Papers.arxiv_2407_02344.two_le_liminf_minAvgAddRepSeq`), and the Section 1 conjecture predicates (`Papers.arxiv_2407_02344.DingZhaoLiminfConjecture` for $\liminf_{m \to \infty} \ell_m \ge 3$ and `Papers.arxiv_2407_02344.AvgDiffRepLimitConjecture` for $\lim_{m \to \infty} g_m = 1$).

2. **Prime Number Theorem and Interval Prime Extraction (`PrimeExtraction.lean`)**:
   - The Prime Number Theorem $\pi(\lfloor x \rfloor_+) \sim x / \log x$ (Lemma 2.2, `Papers.arxiv_2407_02344.primeCounting_floor_isEquivalent_div_log_paper`) and asymptotic existence of primes in $(\alpha x, \beta x)$ and $(\alpha \sqrt{m}, \beta \sqrt{m})$ for all $0 < \alpha < \beta$ (`Papers.arxiv_2407_02344.eventually_exists_prime_between_mul`, `Papers.arxiv_2407_02344.eventually_exists_prime_between_mul_sqrt`).

3. **Additive Bases in Average: $\limsup_{m \to \infty} \ell_m \le 144$ (`AdditiveBases.lean`)**:
   - Chen's quadratic-set union $B = Q_{m+1} \cup Q_{m(m+1)} \cup Q_{2m} \subseteq \mathbb{Z}_p^2$ (`Papers.arxiv_2407_02344.chenQuadSet`, `Papers.arxiv_2407_02344.chenQuadUnion`) and representation bounds $1 \le \sigma_B(c, d) \le 16$ (Lemma 2.1, `Papers.arxiv_2407_02344.chenQuadUnion_addConvolution_bounds`).
   - Additive bases of $\mathbb{Z}_{2p^2}$ of cardinality at most $12p$ for primes $p > 11$ (Lemma 2.4, `Papers.arxiv_2407_02344.exists_addBasis_two_mul_sq_of_prime_gt_eleven`).
   - Generalized doubling transfer (Lemma 2.5, `Papers.arxiv_2407_02344.exists_addBasis_card_le_two_mul`) and the main additive bound $\limsup_{m \to \infty} \ell_m \le 144$ (Theorem 1.1, `Papers.arxiv_2407_02344.limsup_minAvgAddRepSeq_le`).

4. **Subtractive Bases in Average: $\limsup_{m \to \infty} g_m \le 2$ (`SubtractiveBases.lean`)**:
   - Singer's perfect difference set construction in $\mathbb{Z}_{q^2 + q + 1}$ for prime powers $q$ and prime specialization (Lemma 3.1, `Papers.arxiv_2407_02344.exists_finset_addDiffCount_eq_one_of_isPrimePow`, `Papers.arxiv_2407_02344.exists_finset_addDiffCount_eq_one_of_prime`), together with cardinality $|A| = p + 1$ (`Papers.arxiv_2407_02344.card_eq_succ_of_forall_ne_zero_addDiffCount_eq_one`).
   - Generalized subtractive covering transfer (Lemma 3.3, `Papers.arxiv_2407_02344.exists_subBasis_card_le_two_mul`), the main subtractive bound $\limsup_{m \to \infty} g_m \le 2$ (Theorem 1.2, `Papers.arxiv_2407_02344.limsup_minAvgDiffRepSeq_le`), and the complementary evaluation $\liminf_{m \to \infty} g_m = 1$ (`Papers.arxiv_2407_02344.liminf_minAvgDiffRepSeq_eq_one`).

5. **Statement Discrepancies and Adjusted formulations (`Errata.lean`, `## Formalization Notes`)**:
   - Counterexamples on `ZMod 3`, `ZMod 7`/`ZMod 10`/`ZMod 12`, and `ℝ` together with sharp amended statements for the three source-text discrepancies in `arXiv:2407.02344v2`.

## Section-to-Module Mapping

| Paper Section / Label | Informal Content | Lean Module(s) |
|:--- |:--- |:--- |
| Abstract & Section 1 ($\mathcal{H}_m, \ell_m, R_m, \mathcal{K}_m, g_m$) | Representation counts, minimal mean bases, $\ell_m \le R_m$, $\liminf \ell_m \ge 2$, Section 1 conjectures | `Papers/arxiv-2407.02344/Defs.lean` |
| Section 1 & Section 2 (Theorem 1.1) | $\limsup_{m \to \infty} \ell_m \le 144$ | `Papers/arxiv-2407.02344/AdditiveBases.lean` |
| Section 1 & Section 3 (Theorem 1.2) | $\limsup_{m \to \infty} g_m \le 2$ and $\liminf_{m \to \infty} g_m = 1$ | `Papers/arxiv-2407.02344/SubtractiveBases.lean` |
| Section 2 (`Q_k`, $B$, Lemma 2.1, Lemma 2.4, Lemma 2.5) | Chen quadratic sets, bases in $\mathbb{Z}_{2p^2}$, doubling transfer | `Papers/arxiv-2407.02344/AdditiveBases.lean` |
| Section 2 (Lemma 2.2) | Prime Number Theorem and interval prime extraction | `Papers/arxiv-2407.02344/PrimeExtraction.lean` |
| Section 2 & Section 3 (Lemma 2.3, Lemma 3.2) | Total sum identities $\sum \sigma_A = \lvert A\rvert^2$ and $\sum \delta_A = \lvert A\rvert^2$ | `Papers/arxiv-2407.02344/Defs.lean` |
| Section 3 (Lemma 3.1, Lemma 3.3) | Singer difference sets and subtractive doubling transfer | `Papers/arxiv-2407.02344/SubtractiveBases.lean` |
| Formalization Notes | Statement discrepancies, counterexamples, and amended statements | `Papers/arxiv-2407.02344/Errata.lean`, `## Formalization Notes` |
