# Multi-Colouring of Kneser Graphs: Notes on Stahl's Conjecture

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Jan van den Heuvel and Xinyi Xu**, *"Multi-Colouring of Kneser Graphs: Notes on Stahl's Conjecture"* (`arXiv:2407.05730v2`).

## Formalization Notes

All notes below refer to **Jan van den Heuvel and Xinyi Xu**, *"Multi-Colouring of Kneser Graphs: Notes on Stahl's Conjecture"*, `arXiv:2407.05730v2` (8 July 2024).

---

### 1. Theorem 1.7 (`intro.tex` lines 94–96 and `proof2.tex` lines 9–11): Explicit Remainder Condition $r \le k - 1$ at $n = 2k + 1$

- **Compiled source location (`arXiv:2407.05730v2`)**: Section 1, Theorem 1.7 (`intro.tex`, lines 94–96) and its restatement in Subsection 3.1 (`proof2.tex`, lines 9–11), in conjunction with Section 3's standing convention (`proof1.tex`, line 4) and the proof of Theorem 1.7 (`proof2.tex`, lines 16–17).
- **Observation**: Theorem 1.7 states that for integers $n, k, r$ with $n \ge 2k + 1 \ge 3$ and $0 \le r \le \dfrac{k}{n - 2k}$, one has $\chi_{qk - r}(K(n, k)) = qn - 2r$ for all $q \ge 1$. Throughout Section 3 (`proof1.tex`, line 4) and explicitly inside the proof of Theorem 1.7 (`proof2.tex`, lines 16–17: *"If $r = \frac{k}{n - 2k}$ is an integer and $0 < r \le k - 1$, ... since $1 \le r \le k - 1$"*), $r$ represents the remainder parameter satisfying $0 \le r \le k - 1$. Whenever $n \ge 2k + 2$, the bound $r \le \frac{k}{n - 2k} \le \frac{k}{2}$ automatically forces $r \le k - 1$ for every integer $k \ge 1$. At the odd-graph boundary $n = 2k + 1$, however, $\frac{k}{n - 2k} = k$, which permits $r = k$ if $r \le k - 1$ is not stated explicitly; for $r = k$ and $q \ge 2$, $qk - r = (q - 1)k$ is a positive multiple of $k$, so $\chi_{(q - 1)k}(K(2k + 1, k)) = (q - 1)(2k + 1) = qn - 2k - 1 \ne qn - 2k$.
- **Lean witness on the Petersen graph $K(5, 2)$**: `Papers.arxiv_2407_05730.multiChromaticNumber_kneserGraph_fin_five_two_erratum` (`Papers/arxiv_2407_05730/LowerBounds.lean`) verifies that $(n, k, r, q) = (5, 2, 2, 2)$ satisfies $n \ge 2k + 1 \ge 3$, $0 \le r \le \frac{k}{n - 2k}$ ($2 \le \frac{2}{5 - 4} = 2$), $q \ge 1$, and $qk - r = 2 \ge 1$, while $\chi_2(K(5, 2)) = 5 \ne 6 = 2 \cdot 5 - 2 \cdot 2$.
- **Formalized statements**: `Papers.arxiv_2407_05730.multiChromaticNumber_kneserGraph_eq_of_le_div` proves Theorem 1.7 for all $n \ge 2k + 1 \ge 3$ with $r \le k - 1$ made explicit alongside $0 \le r \le \frac{k}{n - 2k}$, and `Papers.arxiv_2407_05730.multiChromaticNumber_kneserGraph_eq_of_le_div_of_two_mul_add_two_le` proves that for $n \ge 2k + 2$, the condition $r \le \frac{k}{n - 2k}$ alone suffices without assuming $r \le k - 1$.

---

### 2. Subsection 3.1 (`proof2.tex`, line 44): Numerical Evaluation in the $(n, k, r) = (145, 30, 17)$ Comparison Example

- **Compiled source location (`arXiv:2407.05730v2`)**: Subsection 3.1, discussion following Theorem 3.1 (`proof2.tex`, line 44).
- **Observation**: For $(n, k, r) = (145, 30, 17)$, the text compares Theorem 1.5's lower bound $\chi_{30q - 17}(K(145, 30)) \ge 145q - 82$ against Theorem 3.1 (Osztényi's bound $qn - \ell r - c + 1$) at $\ell = 3$ ($c > 50$, so $c \ge 51$) and $\ell = 4$ ($c > 16.75$, so $c \ge 17$), printing $145q - 140$ for the resulting Osztényi bound. Evaluating $qn - \ell r - c + 1$ with $r = 17$ gives $145q - 3 \cdot 17 - 51 + 1 = 145q - 101$ at $(\ell, c) = (3, 51)$ and $145q - 4 \cdot 17 - 17 + 1 = 145q - 84$ at $(\ell, c) = (4, 17)$ (the value $140$ arises if $k = 30$ is substituted for $r = 17$ in $3 \cdot 30 + 51 - 1 = 140$). The qualitative conclusion of the paragraph holds unchanged, since $145q - 84 < 145q - 82$.
- **Lean verification**: `Papers.arxiv_2407_05730.osztenyi_comparison_example_145_30_17` (`Papers/arxiv_2407_05730/LowerBounds.lean`) proves both Theorem 1.5's bound $\chi_{30q - 17}(K(145, 30)) \ge 145q - 82$ and the exact best Osztényi values $145q - 101$ (at $\ell = 3$) and $145q - 84$ (at $\ell = 4$), confirming $145q - 84 < 145q - 82$.

---

### 3. Subsection 3.2 (`proof3.tex`, line 203): Inequality $q_0(n, 4) \le 12$ for $n \ge 11$

- **Compiled source location (`arXiv:2407.05730v2`)**: Subsection 3.2, commentary following Proposition 3.6 (`proof3.tex`, line 203), compared with Section 1 (`intro.tex`, lines 121–122).
- **Observation**: Line 203 of `proof3.tex` remarks that *"if $k = 4$ and $n \ge 11$, direct computation shows $q_0(n, 4) = 12$."* Under the defining formula for $q_0(n, k)$ in Subsection 3.2 (`proof3.tex`, line 78), one has $q_0(11, 4) = q_0(12, 4) = 12$, while for $n \ge 13$ the floor decreases (for example $q_0(13, 4) = 11$ and $q_0(20, 4) = 10$), matching the earlier remark in `intro.tex`, lines 121–122 (*"In fact, for larger $n$ even smaller $q$ are enough"*). Because $q_0(n, 4) \le 12$ holds for every $n \ge 11$, the stated consequence on line 204—that $q = 12$ ($\chi_{45}(K(n, 4))$) suffices for every $n \ge 11$—holds without modification.
- **Lean verification**: `Papers.arxiv_2407_05730.stahlQ0_four_values`, `Papers.arxiv_2407_05730.stahlQ0_thirteen_four`, and `Papers.arxiv_2407_05730.stahlQ0_four_le_twelve` (`Papers/arxiv_2407_05730/FiniteReduction.lean`) verify $q_0(9, 4) = q_0(10, 4) = 13$, $q_0(11, 4) = q_0(12, 4) = 12$, $q_0(13, 4) = 11$, and $q_0(n, 4) \le 12$ for all $n \ge 11$.

---

### 4. Subsection 3.2 (`proof3.tex`, lines 209–210): Standing Domain $n \ge 2k + 1$ in Asymptotic Bound (a)

- **Compiled source location (`arXiv:2407.05730v2`)**: Subsection 3.2, item (a) following Proposition 3.6 (`proof3.tex`, lines 209–210), under the standing domain $n \ge 2k + 1$ of Proposition 3.6 (`proof3.tex`, line 160).
- **Observation**: Item (a) states that if $n \ge ck - 1$ for some $c > 2$, then $q_0(n, k) < (n - 2k)\bigl(\frac{c-1}{c-2}\bigr)^{k-1}$. For $2 < c \le 2 + \frac{1}{k}$, the inequality $n \ge ck - 1$ alone allows $n = 2k$, where $q_0(n, k)$ lies outside the domain $n \ge 2k + 1$ of Proposition 3.6 (the denominator $\binom{n - k - 1}{k - 1} - 1$ vanishes at $n = 2k$) and the factor $n - 2k$ on the right-hand side vanishes.
- **Formalized statement**: `Papers.arxiv_2407_05730.stahlQ0_lt_of_const_mul_le` (`Papers/arxiv_2407_05730/FiniteReduction.lean`) explicitly includes the standing domain hypothesis $2k + 1 \le n$ from Proposition 3.6 alongside $2 \le k$, $2 < c$, and $ck - 1 \le n$.

## Source & Attribution

- **Title**: Multi-Colouring of Kneser Graphs: Notes on Stahl's Conjecture
- **Authors**: Jan van den Heuvel and Xinyi Xu (Department of Mathematics, London School of Economics & Political Science)
- **Copyright**: Copyright © 2024 Jan van den Heuvel and Xinyi Xu (retained under the source license below; research first published in the second author's PhD thesis, *Topics in Graph Colouring*, London School of Economics & Political Science, 2023)
- **Source**: https://arxiv.org/abs/2407.05730v2 (`arXiv:2407.05730v2`, 8 July 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided under `CC BY 4.0` on an "as-is" and "as-available" basis without warranties of any kind; see Section 5 of the `CC BY 4.0` legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2407_05730/LowerBounds.lean` and `Papers/arxiv_2407_05730/FiniteReduction.lean`) and companion documentation (`README.md`) constitute an AI-generated formalization adapted from `arXiv:2407.05730v2` by translating the mathematical definitions, statements, and proofs into Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope & Foundations

Every definition, observation, lemma, proposition, theorem, corollary, and concrete numerical benchmark in `arXiv:2407.05730v2` is formalized in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero** `sorry`s and **zero** external megatheorem axioms:

- External combinatorial pillars cited by the paper—specifically Katona's proof of the Erdős–Ko–Rado theorem (`SimpleGraph.indepNum_kneserGraph`), Lovász's Kneser theorem (`SimpleGraph.chromaticNumber_kneserGraph_fin`), and the Hilton–Milner theorem (`Finset.card_le_hiltonMilner_of_sized_intersecting_not_isStarFamily_fin` and `Finset.isStarFamily_of_hiltonMilner_lt_card`)—are all proved unconditionally under standard Lean axioms in `PaperLib`.
- Stahl's 1976 conjecture itself remains open in general and is formalized as the canonical `Prop` definition `SimpleGraph.StahlConjecture` in `PaperLib/Combinatorics/SimpleGraph/MultiColoring/Kneser.lean`; all unconditionally proved special cases in Section 2 ($k = 1$, $n = 2k$, $n = 2k + 1$, $k' = qk$, $k' \le k$, $k = 2$, and $k = 3$) are proved as standalone theorems under standard Lean axioms.
- Minor boundary and arithmetic notes encountered during formalization (such as making the Section 3 remainder bound $r \le k - 1$ explicit in Theorem 1.7 at $n = 2k + 1$) are documented in `## Formalization Notes`.

## Module Layout & Source Correspondence

| Paper Section & Result (`arXiv:2407.05730v2`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| **§1** Definitions of proper $k$-multi-colouring, $(n, k)$-colourability, $\chi_k(G)$, and Kneser homomorphism bridge (`intro.tex:9–33`) | `PaperLib.Combinatorics.SimpleGraph.MultiColoring.Defs` | `SimpleGraph.MultiColoring`, `SimpleGraph.MultiColorable`, `SimpleGraph.multiChromaticNumber`, `SimpleGraph.MultiColoring.equivHomKneserGraph`, `SimpleGraph.coe_multiChromaticNumber_one` |
| **§1** Questions 1.1 & 1.2 equivalence and standard colouring contrast (`intro.tex:18–37`) | `Papers.arxiv_2407_05730.LowerBounds` | `Papers.arxiv_2407_05730.forall_finite_multiColorable_iff_multiChromaticNumber_kneserGraph_le`, `Papers.arxiv_2407_05730.forall_multiColorable_iff_multiChromaticNumber_kneserGraph_le`, `Papers.arxiv_2407_05730.forall_finite_colorable_imp_iff_le` |
| **§1** Conjecture 1.3, Eq. (1), Observation 1.4, and Theorem 1.5 (`intro.tex:41–76`) | `PaperLib.Combinatorics.SimpleGraph.MultiColoring.Kneser` | `SimpleGraph.StahlConjecture`, `SimpleGraph.multiChromaticNumber_kneserGraph_le`, `SimpleGraph.div_le_multiChromaticNumber_kneserGraph_rat`, `SimpleGraph.ceil_div_le_multiChromaticNumber_kneserGraph_int` |
| **§1 & §3.1** Theorem 1.6 and Lemma 3.2, $[2k, 4k)$ optimality, and splitting examples (`intro.tex:80–89`, `proof2.tex:49–108`) | `Papers.arxiv_2407_05730.LowerBounds` | `Papers.arxiv_2407_05730.split_lower_bound_kneserGraph`, `Papers.arxiv_2407_05730.split_index_lower_bound_kneserGraph`, `Papers.arxiv_2407_05730.exists_optimal_split_in_two_mul_four_mul`, `Papers.arxiv_2407_05730.split_example_mul_two_mul_add_one`, `Papers.arxiv_2407_05730.split_example_76_7_4`, `Papers.arxiv_2407_05730.split_example_79_10_6` |
| **§1 & §3.1** Theorem 1.7 (`intro.tex:94–96`, `proof2.tex:9–19`) | `Papers.arxiv_2407_05730.LowerBounds` | `Papers.arxiv_2407_05730.multiChromaticNumber_kneserGraph_eq_of_le_div`, `Papers.arxiv_2407_05730.multiChromaticNumber_kneserGraph_eq_of_le_div_of_two_mul_add_two_le`, `Papers.arxiv_2407_05730.multiChromaticNumber_kneserGraph_fin_five_two_erratum` |
| **§1 & §3.2** Theorem 1.8 (`intro.tex:101–112`, `proof3.tex:15–47`) | `Papers.arxiv_2407_05730.FiniteReduction` | `Papers.arxiv_2407_05730.exists_thresholds_stahl_for_fixed_k`, `Papers.arxiv_2407_05730.multiChromaticNumber_kneserGraph_eq_of_finite_check`, `Papers.arxiv_2407_05730.exists_uniform_thresholds_stahl_for_fixed_k` |
| **§2** Lemma 2.1 & Lemma 2.2 (`previous_work.tex:7–39`) | `PaperLib.Combinatorics.SimpleGraph.MultiColoring.{Defs,Kneser}` | `SimpleGraph.MultiColorable.add`, `SimpleGraph.kneserGraphHomSubTwo`, `SimpleGraph.MultiColorable.sub_two_pred`, `SimpleGraph.multiChromaticNumber_pred_add_two_le` |
| **§2** Theorem 2.3 (a)–(d) (`previous_work.tex:57–65`) | `PaperLib.Combinatorics.SimpleGraph.MultiColoring.Kneser` | `SimpleGraph.multiChromaticNumber_kneserGraph_two_mul`, `SimpleGraph.multiChromaticNumber_kneserGraph_two_mul_add_one`, `SimpleGraph.multiChromaticNumber_kneserGraph_mul`, `SimpleGraph.multiChromaticNumber_kneserGraph_sub`, `SimpleGraph.multiChromaticNumber_kneserGraph_two`, `SimpleGraph.multiChromaticNumber_kneserGraph_three` |
| **§2** Theorem 2.4 (`previous_work.tex:74–76`), Eq. (2) comparison, and lexicographic product bridge (`previous_work.tex:83–93`) | `PaperLib.Combinatorics.SimpleGraph.MultiColoring.{Defs,Kneser}`, `Papers.arxiv_2407_05730.LowerBounds` | `SimpleGraph.multiChromaticNumber_kneserGraph_eq_div_iff_dvd`, `Papers.arxiv_2407_05730.stahl1998_bound_lt_thm_main_bound`, `SimpleGraph.coe_multiChromaticNumber_eq_chromaticNumber_lexProd_top`, `SimpleGraph.indepNum_lexProd_top` |
| **§3.1** Theorem 3.1 (Osztényi's lower bound & dominance, `proof2.tex:23–45`) | `Papers.arxiv_2407_05730.LowerBounds` | `Papers.arxiv_2407_05730.osztenyi_bound_le_thm_main_bound`, `Papers.arxiv_2407_05730.osztenyi_multiChromaticNumber_kneserGraph_ge`, `Papers.arxiv_2407_05730.osztenyi_comparison_example_137_56_31`, `Papers.arxiv_2407_05730.osztenyi_comparison_example_145_30_17` |
| **§3.2** Lemmas 3.3–3.5 and definition of $q_0(n, k)$ (`proof3.tex:5–153`) | `Papers.arxiv_2407_05730.FiniteReduction` | `Papers.arxiv_2407_05730.stahlQ0`, `Papers.arxiv_2407_05730.stahlN0`, `Papers.arxiv_2407_05730.add_le_multiChromaticNumber_kneserGraph_of_stahlQ0_lt`, `Papers.arxiv_2407_05730.kneserHiltonMilnerBound_div_indepNum_lt_real`, `Papers.arxiv_2407_05730.add_le_multiChromaticNumber_kneserGraph_of_stahlN0_lt` |
| **§3.2** Proposition 3.6, asymptotic bounds (a)–(c), $k = 4$ benchmarks, and Corollary 3.7 (`proof3.tex:159–222`) | `Papers.arxiv_2407_05730.FiniteReduction` | `Papers.arxiv_2407_05730.stahlQ0_lt_four_pow_mul`, `Papers.arxiv_2407_05730.stahlQ0_lt_of_const_mul_le`, `Papers.arxiv_2407_05730.stahlQ0_lt_exp_mul`, `Papers.arxiv_2407_05730.stahlQ0_lt_div`, `Papers.arxiv_2407_05730.multiChromaticNumber_kneserGraph_11_4_45_bounds`, `Papers.arxiv_2407_05730.multiChromaticNumber_kneserGraph_le_pred_propagate` |
| **§4** Theorem 4.1 (`conclusion.tex:23–45`) | `Papers.arxiv_2407_05730.LowerBounds` | `Papers.arxiv_2407_05730.forall_finite_multiColorable_iff_iff`, `Papers.arxiv_2407_05730.forall_multiColorable_iff_iff` |

## Verification

Build and lint the complete formalization from the repository root with:

```bash
lake build
lake exe runLinter --no-build Papers.arxiv_2407_05730.LowerBounds Papers.arxiv_2407_05730.FiniteReduction
lake exe axioms --module Papers.arxiv_2407_05730.LowerBounds
lake exe axioms --module Papers.arxiv_2407_05730.FiniteReduction
```
