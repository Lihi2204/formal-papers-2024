# Formalization of `arXiv:2405.12389v1`: Zagreb Connection Indices on Polyomino Chains and Random Polyomino Chains

## Source & Attribution

- **Title**: *Zagreb Connection indices on polyomino chains and random polyomino chains*
- **Author(s)**: Sayle Sigarreta, Hugo Cruz-Suarez
- **Copyright**: Copyright © 2024 Sayle Sigarreta, Hugo Cruz-Suarez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.12389 (`arXiv:2405.12389v1`); arXiv cond-mat.dis-nn (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This development formalizes the entire mathematical content of `arXiv:2405.12389v1` (`template.tex`) in Lean 4 (`v4.36.0`), covering every compiled definition, table entry, lemma, proposition, theorem, corollary, and remark across deterministic and random polyomino chains:

- All results are proved with zero `sorry`s and **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external theorem postulates.
- Five printed threshold and polynomial-coefficient discrepancies in `arXiv:2405.12389v1` (Propositions 5, 6, 9, 10 and Theorem 8) are explicitly refuted on canonical carriers and proved in their sharp repaired forms; see [Formalization Notes](#formalization-notes).
- All declarations for this paper live inside `namespace Papers.arxiv_2405_12389`.

## Upstream Shared Carriers

Rather than reimplementing lattice polyominoes, graph invariants, or probability foundations locally, the formalization builds directly on canonical upstream libraries:

- **`Mathlib`**: `SimpleGraph`, shortest-path distance (`SimpleGraph.dist`), `MeasureTheory.Measure.infinitePi`, `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.strong_law_ae_real`, `ProbabilityTheory.variance`, `ProbabilityTheory.gaussianReal`, and `MeasureTheory.TendstoInDistribution`.
- **`TauCeti`**: `TauCeti.Probability.Independence.DisjointBlocks` (`blockSigma`, `indep_blockSigma_of_disjoint`) for block-σ-algebra independence of window functionals.
- **`PaperLib`**:
  - `PaperLib.Combinatorics.Grid.Polyomino`: `gridGraphZ2`, `polyominoGraph`, `IsPolyomino`, `IsNOmino`, and planar lattice isometries.
  - `PaperLib.Combinatorics.TopologicalIndex.Connection`: `SimpleGraph.secondDegree` ($\tau_v$), `firstZagrebConnectionIndexNat`/`firstZagrebConnectionIndex` ($ZC_1$), and `secondZagrebConnectionIndexNat`/`secondZagrebConnectionIndex` ($ZC_2$), with distance-2 characterizations and graph-isomorphism invariance.
  - `PaperLib.Probability.CentralLimitTheorem.LindebergFeller`: `IsLindebergArray.tendsto_charFun_sum` for the central limit theorem via Bernstein big-block/small-block decomposition.

## Module Architecture

| Module | Summary |
| :--- | :--- |
| [`Papers/arxiv_2405_12389.lean`](Papers/arxiv_2405_12389/) | Root umbrella importing and exporting all 15 paper modules |
| [`Chain.lean`](Papers/arxiv_2405_12389/Chain.lean) | Lattice polyomino chain construction on `gridGraphZ2`, `IsNOmino` proof, `zc1Chain`/`zc2Chain`, link–segment bijection, special families (`Li_n`, `Z_n`, `PC_n^1`, `PC_n^2`, `PC_{n,k}`), and all 31 Table 2 values + $n = 7$ evaluations |
| [`StepRecurrence.lean`](Papers/arxiv_2405_12389/StepRecurrence.lean) | Reversal graph isomorphism `polyominoChainGraphReverseIso`, one-step recurrences ($n \ge 5$ for $ZC_1$, $n \ge 6$ for $ZC_2$), and sharp bounds/monotonicity for $g_1, g_2$ |
| [`WordCount.lean`](Papers/arxiv_2405_12389/WordCount.lean) | Telescoping window sums and 3-/4-letter word-count expansions (Eqs. (2.2), (2.6)) |
| [`SegmentDecomp.lean`](Papers/arxiv_2405_12389/SegmentDecomp.lean) | Segment-length statistics $\gamma_1, \dots, \gamma_5$ and interior pair/segment append decompositions |
| [`ClosedFormZC1.lean`](Papers/arxiv_2405_12389/ClosedFormZC1.lean) | General closed-form formula for $ZC_1(PC_n)$ ($n \ge 4$, Theorem 1) |
| [`ClosedForm.lean`](Papers/arxiv_2405_12389/ClosedForm.lean) | General closed-form formula for $ZC_2(PC_n)$ ($n \ge 5$, Theorem 2) |
| [`SpecialFamilies.lean`](Papers/arxiv_2405_12389/SpecialFamilies.lean) | Closed forms for $PC_n^1$, $PC_n^2$, $PC_{n,1}=Li_n$, $PC_{n,2}=Z_{2n}$, and $PC_{n,k}$ ($k \ge 3$) (Corollaries 1–3, Remark 1) |
| [`Extremal.lean`](Papers/arxiv_2405_12389/Extremal.lean) | Global linear/zigzag extrema (Propositions 3–4) and separation/non-monotonicity examples (Remark 2) |
| [`SingleDefect.lean`](Papers/arxiv_2405_12389/SingleDefect.lean) | Single-defect and two-defect ordering chains (repaired Propositions 5–6 with $n = 5..8$ counterexamples), cross-comparison, and reversal symmetry (Remark 3) |
| [`FixedKinkExtrema.lean`](Papers/arxiv_2405_12389/FixedKinkExtrema.lean) | Fixed-`(n, X_2)` extremal link families and $ZC_1$ bounds (Section 2) |
| [`FixedKinkExtremaZC2.lean`](Papers/arxiv_2405_12389/FixedKinkExtremaZC2.lean) | Fixed-`(n, X_2)` $ZC_2$ lower and upper bounds (Section 2) |
| [`DependentLimit.lean`](Papers/arxiv_2405_12389/DependentLimit.lean) | SLLN and CLT for bounded $m$-dependent stationary window functionals via Lindeberg–Feller |
| [`RandomChain.lean`](Papers/arxiv_2405_12389/RandomChain.lean) | Canonical `Measure.infinitePi` probability space for $RPC(n, p)$, $8$-state triple Markov chain stabilization ($P^k = P^3$), and $m$-dependent covariance lemmas |
| [`RandomMoments.lean`](Papers/arxiv_2405_12389/RandomMoments.lean) | Expectations, sharp variances, strong laws of large numbers (Propositions 9–10), and printed-formula counterexamples |
| [`RandomAsymptotics.lean`](Papers/arxiv_2405_12389/RandomAsymptotics.lean) | Central Limit Theorems for $ZC_1(RPC_n)$ and $ZC_2(RPC_n)$ (Theorems 7–8) and Theorem 8 counterexamples |

## Source-to-Lean Correspondence

| Paper Location (`arXiv:2405.12389v1`) | Content | Lean Declarations (`Papers.arxiv_2405_12389.*`) |
| :--- | :--- | :--- |
| §1 (Fig. 1), §2 (Fig. 4) | Second degree $\tau_v$, $ZC_1$, $ZC_2$, polyomino chains, $Li_n$, $Z_n$, segments $(l_1, \dots, l_m)$ | `SimpleGraph.secondDegree`, `firstZagrebConnectionIndex`, `secondZagrebConnectionIndex`, `polyominoChainGraph`, `isNOmino_polyominoCellFinset`, `zc1Chain`, `zc2Chain`, `linearLinks`, `zigzagLinks`, `segmentsOfLinks`, `linksOfSegments` |
| §2, Proof of Theorem 1 (Eqs. (2.1)–(2.2), Table 1) | One-step recurrence $g_1$ and 3-word expansion for $ZC_1$ | `g1`, `zc1Chain_append`, `zc1Chain_eq_take_two_add_tripleCount` |
| §2, Theorem 1 | Closed form for $ZC_1(PC_n)$ ($n \ge 4$) | `gamma1`, `gamma2`, `zc1Chain_closed_form`, `zc1ChainReal_closed_form` |
| §2, Proof of Theorem 2 (Eqs. (2.5)–(2.6)) | One-step recurrence $g_2$ and 4-word expansion for $ZC_2$ | `g2`, `zc2Chain_append`, `zc2Chain_eq_take_three_add_quadCount` |
| §2, Theorem 2 | Closed form for $ZC_2(PC_n)$ ($n \ge 5$) | `gamma3`, `gamma4`, `gamma5`, `zc2FormulaReal`, `zc2Chain_closed_form`, `zc2ChainReal_closed_form` |
| §2, Table 2 | Exact $ZC_1$ and $ZC_2$ values for all chains with $2 \le n \le 6$ | `zc1Chain_two` through `zc2Chain_six_2222` (31 theorems) |
| §2, Corollary 1 | Closed forms for $PC_n^1$ ($l_1 = 2, l_2 = n - 1$) | `pc1Links`, `zc1Chain_pc1Links`, `zc2Chain_pc1Links`, `zc1ChainReal_pc1Links`, `zc2ChainReal_pc1Links` |
| §2, Corollary 2 | Closed forms for $PC_n^2$ ($l_1 = l_m = 2$, $l_2, \dots, l_{m-1} \ge 3$) | `pc2Links`, `zc1Chain_pc2Links`, `zc2Chain_pc2Links`, `zc1ChainReal_pc2Links`, `zc2ChainReal_pc2Links` |
| §2, Remark 1 & Corollary 3 | Periodic chains $PC_{n,k}$ ($k = 1, 2$, and $k \ge 3$) | `unitPeriodicLinks`, `zc1Chain_unitPeriodicLinks_one`, `zc2Chain_unitPeriodicLinks_one`, `zc1Chain_unitPeriodicLinks_two`, `zc2Chain_unitPeriodicLinks_two`, `zc1Chain_unitPeriodicLinks`, `zc2Chain_unitPeriodicLinks` |
| §2, Proposition 3 | Global extrema $Li_n$ and $Z_n$ for $ZC_1$ ($n \ge 3$) | `zc1Chain_linearLinks`, `zc1Chain_zigzagLinks`, `zc1Chain_linearLinks_le`, `zc1Chain_le_zigzagLinks`, `zc1Chain_eq_linearLinks_iff`, `zc1Chain_eq_zigzagLinks_iff` |
| §2, Proposition 4 | Global extrema $Li_n$ and $Z_n$ for $ZC_2$ ($n \ge 3$) | `zc2Chain_linearLinks`, `zc2Chain_zigzagLinks`, `zc2Chain_linearLinks_le`, `zc2Chain_le_zigzagLinks`, `zc2Chain_eq_linearLinks_iff`, `zc2Chain_eq_zigzagLinks_iff` |
| §2, Remark 2 | $ZC_1 < ZC_2$ separation ($n \ge 2$) and $X_2$ non-monotonicity | `zc1Chain_lt_zc2Chain`, `remark_re1_nonmono_zc1`, `remark_re1_nonmono_zc2`, `remark_re1_equal_zc1`, `remark_re1_equal_zc2` |
| §2, Proposition 5 | Single- and two-defect $ZC_1$ chain (repaired $n \ge 7$; counterexamples $n = 5, 6$) | `prop3_zc1_ascending`, `prop3_zc1_descending`, `prop3_zc1_twoEnd`, `prop3_counterexample_n5_asc`, `prop3_counterexample_n5_desc`, `prop3_counterexample_n6_asc`, `prop3_counterexample_n6_desc` |
| §2, Proposition 6 | Single- and two-defect $ZC_2$ chain (repaired $n \ge 9$; counterexamples $n = 5..8$) | `prop4_zc2_ascending`, `prop4_zc2_descending`, `prop4_zc2_twoEnd`, `prop4_counterexample_n5_asc`, `prop4_counterexample_n6_asc`, `prop4_counterexample_n7_asc`, `prop4_counterexample_n8_asc`, `prop4_counterexample_n8_desc` |
| §2, Remark 3 | Two-end cross comparison ($n \ge 6$) and defect reversal symmetry | `zc1Chain_twoEndTwoLinks_lt`, `zc2Chain_twoEndTwoLinks_lt`, `singleTwoLinks_reverseIso`, `singleOneLinks_reverseIso` |
| §2, Fixed-`(n, X_2)` extrema | Min/max $ZC_1$ and $ZC_2$ at fixed square count $n$ and kink count $X_2$ | `minX2Links`, `maxZC1X2Links`, `maxZC2X2Links`, `zc1Chain_minX2Links_le`, `zc1Chain_le_maxZC1X2Links`, `zc2Chain_minX2Links_le`, `zc2Chain_le_maxZC2X2Links` |
| §1 (Figs. 2–3), §3, Remark 4 | Random polyomino chain $RPC(n, p)$ and Markov stabilization $P^k = P^3$ ($k \ge 3$) | `IsRandomPolyominoLinks`, `canonicalRandomPolyominoMeasure`, `tripleMarkovMatrix`, `tripleStationaryDist`, `tripleMarkovMatrix_pow_three_pos`, `vecMul_tripleStationaryDist_tripleMarkovMatrix`, `tripleMarkovMatrix_pow_eq_three` |
| §3, Theorem 7 | Central Limit Theorem for $ZC_1(RPC_n)$ | `tendstoInDistribution_randomZC1_norm` |
| §3, Theorem 8 | Repaired Central Limit Theorem for $ZC_2(RPC_n)$ and counterexamples | `tendstoInDistribution_randomZC2_norm`, `zc2AsymptoticVar_ne_printed_at_zero`, `zc2AsymptoticVar_ne_printed_at_one`, `zc2AsymptoticVar_ne_printed_at_half`, `not_tendstoInDistribution_randomZC2_printed` |
| §3, Proposition 9 | Exact $\mathbb{E}(ZC_1)$, repaired $\mathbb{V}(ZC_1)$, SLLN, and counterexample | `integral_randomZC1`, `variance_randomZC1`, `ae_tendsto_randomZC1_div_n`, `variance_randomZC1_ne_printed_at_six_half` |
| §3, Proposition 10 | Repaired $\mathbb{E}(ZC_2)$, $\mathbb{V}(ZC_2)$, SLLN, and counterexamples | `integral_randomZC2`, `variance_randomZC2`, `ae_tendsto_randomZC2_div_n`, `integral_randomZC2_ne_printed_at_five_half`, `integral_randomZC2_ne_printed_typo_corrected_at_six_third`, `variance_randomZC2_ne_printed_at_eight_half`, `not_ae_tendsto_randomZC2_div_n_printed` |

## Formalization Notes

During the formalization of Saylé Sigarreta and Hugo Cruz-Suárez, *Zagreb Connection indices on polyomino chains and random polyomino chains* (`arXiv:2405.12389v1`, compiled source `template.tex`), five statement discrepancies were identified where published threshold hypotheses or polynomial coefficients do not hold as printed. Each item below cites the exact compiled location in `arXiv:2405.12389v1`, exhibits compiling counterexamples in the Lean development, and states the sharp repaired result proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Proposition 5 (Section 2, `template.tex` L864–876): Threshold for Single-Defect $ZC_1$ Chains

- **Printed statement**: The main ascending and descending strict chains of single-defect polyomino chains
  $$ZC_1(Li_n) < ZC_1(PC(1,\dots,1,2)) < ZC_1(PC(1,\dots,1,2,1)) < ZC_1(PC(1,\dots,1,2,1,1)) = ZC_1(PC(1^i, 2, 1^{n-3-i}))$$
  and
  $$ZC_1(Z_n) > ZC_1(PC(2,\dots,2,1)) > ZC_1(PC(2,\dots,2,1,2)) > ZC_1(PC(2,\dots,2,1,2,2)) = ZC_1(PC(2^i, 1, 2^{n-3-i}))$$
  are stated for $n \ge 5$ (L865), whereas the proof (L878) explicitly specializes to $n \ge 7$.
- **Mathematical discrepancy**: For $n = 5$ and $n = 6$, the strict inequalities at the third/fourth positions fail (the paper's own Table 2 at L630–646 confirms these exact values):
  - At $n = 5$, $PC(1, \dots, 1, 2) = PC(2, 1, 1)$ has $ZC_1 = 130$, while $PC(1, 2, 1)$ has $ZC_1 = 132$, giving $ZC_1(PC(2, 1, 1)) < ZC_1(PC(1, 2, 1))$ instead of the reversed chain; on the descending side, $ZC_1(PC(2, 1, 2)) = 144 = ZC_1(PC(1, 2, 2))$.
  - At $n = 6$, $ZC_1(PC(1, 1, 2, 1)) = 166 = ZC_1(PC(1, 2, 1, 1))$ and $ZC_1(PC(2, 2, 1, 2)) = 192 = ZC_1(PC(2, 1, 2, 2))$.
- **Compiled Lean counterexamples** (`Papers.arxiv_2405_12389.SingleDefect`):
  - `prop3_counterexample_n5_asc`, `prop3_counterexample_n5_desc`, `prop3_counterexample_n6_asc`, `prop3_counterexample_n6_desc`.
- **Sharp repair**: The main ascending and descending chains hold sharply for $n \ge 7$ (`prop3_zc1_ascending`, `prop3_zc1_descending`), while the two-defect "Moreover" inequalities hold for $n \ge 6$ as stated (`prop3_zc1_twoEnd`).

---

### 2. Proposition 6 (Section 2, `template.tex` L907–920): Threshold and Link Typo for Single-Defect $ZC_2$ Chains

- **Printed statement**: The four-step ascending and descending chains of single-defect polyomino chains for $ZC_2$ are stated for $n \ge 5$ (L908), and L913 prints `PC(2, 2, ..., 2, 1, 2, 2)` with one fewer trailing `2` than `PC(2, 2, ..., 2, 1, 2, 2, 2)` (compare L918).
- **Mathematical discrepancy**: The strict inequalities fail at $n = 5, 6, 7, 8$:
  - $n = 5$: $ZC_2(PC(2, 1, 1)) = 181 < 188 = ZC_2(PC(1, 2, 1))$.
  - $n = 6$: $ZC_2(PC(1, 1, 2, 1)) = 239 = ZC_2(PC(1, 2, 1, 1))$.
  - $n = 7$: $ZC_2(PC(1, 2, 1, 1, 1)) = 288 < 290 = ZC_2(PC(1, 1, 2, 1, 1))$.
  - $n = 8$: $ZC_2(PC(1, 1, 1, 2, 1, 1)) = 339 = ZC_2(PC(1, 1, 2, 1, 1, 1))$ and $ZC_2(PC(2, 2, 2, 1, 2, 2)) = 422 = ZC_2(PC(2, 2, 1, 2, 2, 2))$.
  In addition, the plateau index range $\lfloor(n-2)/2\rfloor \le i \le n - 7$ requires $n \ge 9$ for $n - 6 \ge 3$ links on each side of the defect (and $n - 7 \ge 2$).
- **Compiled Lean counterexamples** (`Papers.arxiv_2405_12389.SingleDefect`):
  - `prop4_counterexample_n5_asc`, `prop4_counterexample_n6_asc`, `prop4_counterexample_n7_asc`, `prop4_counterexample_n8_asc`, `prop4_counterexample_n8_desc`.
- **Sharp repair**: With the missing trailing `2` restored in L913, the main ascending and descending chains hold sharply for $n \ge 9$ (`prop4_zc2_ascending`, `prop4_zc2_descending`), and the two-defect "Moreover" inequalities hold for $n \ge 8$ as stated (`prop4_zc2_twoEnd`).

---

### 3. Proposition 9 (Section 3, `template.tex` L1029–1030): Variance $\mathbb{V}(ZC_1(RPC_n))$

- **Printed statement**: For $n \ge 6$,
  $$\mathbb{V}_{\text{printed}}(ZC_1(RPC_n)) = 4\bigl(-6972 + (324n + 2680)p + (-464n + 1360)p^2 + (364n - 1584)p^3 + (-252n + 1128)p^4 + (48n - 256)p^5 + (-20n + 104)p^6\bigr).$$
- **Mathematical discrepancy**: The constant-in-$n$ coefficients on $1, p, p^2, p^3, p^4, p^5, p^6$ are misprinted (in particular, a deterministic chain at $p = 0$ or $p = 1$ must have zero variance, whereas the printed formula evaluates to $-27888$ at $p = 0$). At $n = 6, p = 1/2$, the printed formula evaluates to $-19857 < 0$, whereas the true variance is $879/4 > 0$.
- **Compiled Lean counterexample** (`Papers.arxiv_2405_12389.RandomMoments`):
  - `printedZC1Variance`, `variance_randomZC1_ne_printed_at_six_half`.
- **Sharp repair**: For all $n \ge 6$ and $p \in (0, 1)$,
  $$\mathbb{V}(ZC_1(RPC_n)) = 4\bigl((81n - 260)p + (-116n + 412)p^2 + (91n - 396)p^3 + (-63n + 282)p^4 + (12n - 64)p^5 + (-5n + 26)p^6\bigr),$$
  proved in `variance_randomZC1`.

---

### 4. Proposition 10 (Section 3, `template.tex` L1053–1063): Expectation, Variance, and Strong Law for $ZC_2(RPC_n)$

- **Printed statement**:
  - L1053 ($n \ge 5$): $\mathbb{E}_{\text{printed}}(ZC_2(RPC_n)) = 75n - 159 + (-23n + 71)p + (4n - 30)p^2 + (-134n + 65)p^3 + 5(n - 5)p^4$.
  - L1057–1061 ($n \ge 8$): $\mathbb{V}_{\text{printed}}(ZC_2(RPC_n)) = 33750n - 115200 + (-19893n + 91222)p + (5279n - 93671)p^2 + (-8799n - 127136)p^3 + (2593n - 48519)p^4 + (1930n - 11394)p^5 + (-1751n + 12579)p^6 + (890n - 5954)p^7 + (-175n + 1177)p^8$.
  - L1063: $ZC_2(RPC_n)/n \xrightarrow{\text{a.s.}} 75 - 23p + 4p^2 - 13p^3 + 5p^4$.
- **Mathematical discrepancy**:
  - In addition to the `-134` typographical error in $\mathbb{E}(ZC_2(RPC_n))$, the printed polynomial coefficients in $p$ do not match $\mathbb{E}[g_2(L_1, L_2, L_3, L_4)] = 75 - 20p - 8p^2 + 2p^3 - p^4$ (differing from the printed slope $75 - 23p + 4p^2 - 13p^3 + 5p^4$ by $3p(1 - p)^2(1 - 2p)$, which is nonzero for all $p \in (0, 1) \setminus \{1/2\}$). At $n = 5, p = 1/2$, the true expectation is $383/2$ while the printed formula evaluates to $927/8$; even after changing `-134` to `-13`, at $n = 6, p = 1/3$ the true expectation is $21686/81$ vs. $21674/81$.
  - The printed variance has incorrect coefficients across all powers $p^0, \dots, p^8$ (failing to vanish at $p = 0$ and $p = 1$, evaluating to $154800$ at $n = 8, p = 0$ and $-186304 < 0$ at $n = 8, p = 1$, and evaluating to $20906153/256$ vs. the true $202831/256$ at $n = 8, p = 1/2$).
  - The printed strong-law limit fails at $p = 1/3$ (`5456/81` vs. true limit `5468/81`).
- **Compiled Lean counterexamples** (`Papers.arxiv_2405_12389.RandomMoments`):
  - `printedZC2Expectation`, `printedZC2Variance`, `printedZC2MeanSlope`, `integral_randomZC2_ne_printed_at_five_half`, `integral_randomZC2_ne_printed_typo_corrected_at_six_third`, `variance_randomZC2_ne_printed_at_eight_half`, `not_ae_tendsto_randomZC2_div_n_printed`.
- **Sharp repair** (`Papers.arxiv_2405_12389.RandomMoments`):
  - Expectation ($n \ge 5$, `integral_randomZC2`):
    $$\mathbb{E}(ZC_2(RPC_n)) = 75n - 159 + (-20n + 56)p + (-8n + 30)p^2 + (2n - 10)p^3 + (-n + 5)p^4.$$
  - Variance ($n \ge 8$, `variance_randomZC2`):
    $$\mathbb{V}(ZC_2(RPC_n)) = (400n - 1380)p + (304n - 1582)p^2 + (-782n + 3494)p^3 + (131n - 747)p^4 + (40n - 340)p^5 + (-116n + 712)p^6 + (30n - 204)p^7 + (-7n + 47)p^8.$$
  - Strong law (`ae_tendsto_randomZC2_div_n`): $ZC_2(RPC_n)/n \xrightarrow{\text{a.s.}} 75 - 20p - 8p^2 + 2p^3 - p^4$.

---

### 5. Theorem 8 (Section 3, `template.tex` L1009–1018): Central Limit Theorem for $ZC_2(RPC_n)$

- **Printed statement**:
  $$\frac{ZC_2(RPC_n) - (75 - 23p + 4p^2 - 13p^3 + 5p^4)n}{\sqrt{n}} \xrightarrow{d} N(0, \sigma^2),$$
  with $\sigma_{\text{printed}}^2 = 11250 - 6796p + 2176p^2 - 3690p^3 + 1820p^4 - 152p^5$.
- **Mathematical discrepancy**:
  - For every $p \in (0, 1) \setminus \{1/2\}$, the centering slope differs from $\mu_2(p) = 75 - 20p - 8p^2 + 2p^3 - p^4$ by $3p(1 - p)^2(1 - 2p) \neq 0$, so $(ZC_2(RPC_n) - \mu_{\text{printed}} n)/\sqrt{n} \to \pm\infty$ a.s. and cannot converge in distribution to any real-valued Gaussian random variable (verified formally at $p = 1/3$).
  - The printed variance polynomial $\sigma_{\text{printed}}^2$ fails to vanish at $p = 0$ ($11250 \neq 0$) and $p = 1$ ($4608 \neq 0$), and at $p = 1/2$ evaluates to $32175/4$ whereas the true limiting variance $\mathbb{V}(Y_0) + 2\sum_{r=1}^{3} \mathrm{Cov}(Y_0, Y_r)$ equals $47637/256$.
- **Compiled Lean counterexamples** (`Papers.arxiv_2405_12389.RandomAsymptotics`):
  - `printedZC2AsymptoticVar`, `zc2AsymptoticVar_ne_printed_at_zero`, `zc2AsymptoticVar_ne_printed_at_one`, `zc2AsymptoticVar_ne_printed_at_half`, `not_tendstoInDistribution_randomZC2_printed`.
- **Sharp repair** (`tendstoInDistribution_randomZC2_norm`):
  $$\frac{ZC_2(RPC_n) - (75 - 20p - 8p^2 + 2p^3 - p^4)n}{\sqrt{n}} \xrightarrow{d} \mathcal{N}\!\left(0,\; p(1 - p)(400 + 704p - 78p^2 + 53p^3 + 93p^4 - 23p^5 + 7p^6)\right).$$
