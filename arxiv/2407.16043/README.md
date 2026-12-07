# A Generalization of Conjugation of Integer Partitions (`arXiv:2407.16043`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below cite compiled lines of `rc.tex` (`arXiv:2407.16043`, DOI `10.37236/13489`). Counterexamples on genuine mathematical carriers (without Lean totalization artifacts) and sharp amended theorems are formally verified in [`Errata.lean`](Papers/arxiv_2407_16043/Errata.lean), [`GeneratingFunctions.lean`](Papers/arxiv_2407_16043/GeneratingFunctions.lean), [`RemainderDiagram.lean`](Papers/arxiv_2407_16043/RemainderDiagram.lean), and [`CoefficientTheorem.lean`](Papers/arxiv_2407_16043/CoefficientTheorem.lean).

### 1. Boundary Hypotheses $m \ge 1$ and $r + c + m \ge 2$ in Theorem 3

- **Source location**: Theorem 3 (`rc.tex:487-498`) and First/Second Proofs (`rc.tex:1396-1679`).
- **Note**: The theorem states the fixed-statistics generating function for an arbitrary length-$m$ remainder sequence $\boldsymbol{\rho} \in \{1,\dots,s-1\}^m$ and integers $r, c \ge 0$ as
  $$q^{|\boldsymbol{\rho}|} Q^{-\mathrm{wmaj}(\boldsymbol{\rho})+\binom{m}{2}+r+c} \left(\begin{bmatrix} r+m-1 \\ m-1 \end{bmatrix}_Q \begin{bmatrix} r+c+m-2 \\ c \end{bmatrix}_Q + Q^{m-1} \begin{bmatrix} r+m \\ m \end{bmatrix}_Q \begin{bmatrix} r+c+m-2 \\ c-1 \end{bmatrix}_Q\right)$$
  (where $Q = q^s$), implicitly assuming the standard $q$-binomial extension $\left[\begin{smallmatrix} n \\ k \end{smallmatrix}\right]_Q = 0$ for $k < 0$ when $c = 0$, while omitting the upper-negativity boundary $r + c + m \ge 2$ and the non-emptiness hypothesis $m \ge 1$:
  1. When $m = 1, r = 0, c = 0$ (`s = 2`, $\boldsymbol{\rho} = (1)$), $r + c + m - 2 = -1 < 0$. The unique partition with these invariants is $(1) \vdash 1$, giving true generating function $q$. Under the standard signed-integer convention $\left[\begin{smallmatrix} n \\ k \end{smallmatrix}\right]_Q = 0$ unless $0 \le k \le n$, both summands vanish and the formula evaluates to $0 \ne q$.
  2. When $m = 0$ (`s = 2`, $\boldsymbol{\rho} = ()$, $r = 0, c = 0$), the unique partition is the empty partition $(0) \vdash 0$ with generating function $1$, whereas Theorem 3 evaluates at negative lower indices $m - 1 = -1$ and $c - 1 = -1$, yielding $0 \ne 1$ under any $\mathbb{Z}$-indexed Gaussian binomial convention vanishing at $k = -1$. Similarly, at $m = 0, r = 0, c = 1$ no partition exists (generating function $0$), whereas any upper-negation convention satisfying $B(-1,-1) = 0, B(0,0) = 1, B(-1,0) = 1$ yields $1 \ne 0$.
- **Lean witnesses**: `erratum_E1_one_zero_zero`, `erratum_E1_zero_zero_zero`, and `erratum_E1_zero_zero_one` in [`Errata.lean`](Papers/arxiv_2407_16043/Errata.lean).
- **Amended formalization**:
  - For $1 \le m$ and $2 \le r + c + m$, the signed-integer `qBinomInt` form holds verbatim (`coeffRC_partSeries_eq_qBinomInt` in [`CoefficientTheorem.lean`](Papers/arxiv_2407_16043/CoefficientTheorem.lean)).
  - For all $1 \le m$ and all $r, c \ge 0$ (including $(m,r,c) = (1,0,0)$), the formula holds with an explicit `if c = 0 then 0 else ...` guard on the second bracket term (`coeffRC_partSeries_eq_coefficientFormula`, `coeffRC_partSeries_singleton_zero_zero`).
  - For $m = 0$, the exact generating series is given by `coeffRC_partSeries_nil` (`EmptyGeneratingFunction` / `CoefficientTheorem`).

### 2. Non-Empty Remainder Sequence Hypothesis $m \ge 1$ in Theorem 13

- **Source location**: Theorem 13 (`rc.tex:921-934`).
- **Note**: Although Lemma 8 (`rc.tex:678`) explicitly states $m \ge 1$, Lemma 11, Lemma 12, Eq. (4.1), and Lemma 14 explicitly refer to $\gamma_m$ (tacitly requiring $m \ge 1$), and the empty remainder sequence $m = 0$ is handled separately in Lemma 7 (`rc.tex:634-642`), the statement of Theorem 13 indexes syntactically over $i \ge m$ without stating $m \ge 1$. At $m = 0$, every summand $i \ge 0$ carries $\left[\begin{smallmatrix} i-1 \\ -1 \end{smallmatrix}\right]_Q = 0$ under the standard signed-integer convention `qBinomInt` ($0 \le k \le n$), making the formula vanish identically ($0 \ne 1$) and miss the empty partition $(0) \vdash 0$ of weight $1$ (while any nonempty partition of $2$ with empty remainder sequence modulo $2$ has `r_2 = c_2 = 1`, weight $R C$).
- **Lean witnesses**: `erratum_E3_empty_rem` (together with `sCellCount_pos_of_remSeq_eq_nil` and `sum_partition_two_size_two_remSeq_nil`) in [`Errata.lean`](Papers/arxiv_2407_16043/Errata.lean).
- **Amended formalization**: `hm : 1 ≤ m` is included explicitly in `pow_wmaj_mul_partSeries_eq` and `partSeries_eq_theogen` ([`GeneratingFunctions.lean`](Papers/arxiv_2407_16043/GeneratingFunctions.lean)), while $m = 0$ is handled separately by `emptyPartSeries_eq_one_add_formalSum` / `emptyPartSeries_eq_one_add_sum` ([`EmptyGeneratingFunction.lean`](Papers/arxiv_2407_16043/EmptyGeneratingFunction.lean)).

### 3. Strict-Ascent and First-Cell Conditions in Extended Remainder-Diagram Compatibility

- **Source location**: `rc.tex:1103-1105` (prose definition of compatibility), compared against Construction 3 (`rc.tex:1134-1178`), blow-up insertion $\nu^+ \leftarrow_s \boldsymbol{\rho}$ (`rc.tex:828-830, 1343`), and `rc.tex:1097-1100`.
- **Note**: `rc.tex:1103-1105` states that a remainder diagram with coloured cells in rows $\boldsymbol{\gamma} = (\gamma_1, \dots, \gamma_m)$ is compatible with $\boldsymbol{\rho} = (\rho_1, \dots, \rho_m)$ if *"for any weak descent $\rho_{k-1} \ge \rho_k$ of $\boldsymbol{\rho}$ the coloured cell in row $\gamma_k$ is yellow if and only if $\gamma_{k-1} = \gamma_k - 1$"*. It omits the converse constraint that a coloured cell at index $k$ is **never** yellow when $k = 1$ or when $\rho_{k-1} < \rho_k$ (a strict ascent). Without that constraint, the yellow-first condition (`rc.tex:1097-1100`) allows a diagram with $\nu = (1, 1)$, green cell $(1, 2)$, and yellow cell $(2, 2)$ to satisfy the prose condition for $\boldsymbol{\rho} = (1, 2)$ vacuously (no weak descents), yet inserting $\boldsymbol{\rho} = (1, 2)$ at $s = 3$ produces non-antitone row lengths $(4, 5)$, which is not a partition.
- **Lean witness**: `erratumE4Diagram` and `erratum_E4_incompatibility` in [`Errata.lean`](Papers/arxiv_2407_16043/Errata.lean).
- **Amended formalization**: `RemainderDiagram.IsCompatible` ([`RemainderDiagram.lean`](Papers/arxiv_2407_16043/RemainderDiagram.lean)) enforces the full equivalence: the $k$-th coloured cell is yellow iff $k > 0 \wedge \rho_{k-1} \ge \rho_k \wedge \gamma_{k-1} + 1 = \gamma_k$, matching `RemainderDiagram.ofPartition` (`isCompatible_ofPartition`), blow-up insertion (`compatibleRemainderDiagramEquiv`), and the reduction bijection (`reduceDiagramEquiv`).

## Source & Attribution

- **Title**: *A Generalization of Conjugation of Integer Partitions*
- **Author(s)**: Seamus Albion, Theresia Eisenkölbl, Ilse Fischer, Moritz Gangl, Hans Höngesberg, Christian Krattenthaler, Martin Rubey
- **Copyright**: Copyright © 2025 Seamus Albion, Theresia Eisenkölbl, Ilse Fischer, Moritz Gangl, Hans Höngesberg, Christian Krattenthaler, Martin Rubey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.16043 (`arXiv:2407.16043v2`); DOI: https://doi.org/10.37236/13489; The Electronic Journal of Combinatorics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, constructions, lemmas, propositions, theorems, corollaries, remarks, and worked examples in `rc.tex` are formalized inside `namespace Papers.arxiv_2407_16043`, imported publicly via [`Papers/arxiv-2407.16043.lean`](Papers/arxiv_2407_16043/). Every theorem is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems, zero open-conjecture assumptions, and zero custom axioms.

Three minor boundary/definitional omissions in the compiled LaTeX source (each concerning excluded small-parameter boundary cases or a strict-ascent clause in diagram compatibility) are repaired with exact sharp hypotheses in the main theorems and accompanied by formal counterexamples on genuine mathematical carriers in [`Errata.lean`](Papers/arxiv_2407_16043/Errata.lean); see `## Formalization Notes`.

## Shared Canonical Carriers Reused

- Integer partitions and conjugation: `Nat.Partition` (`Mathlib.Combinatorics.Enumerative.Partition.Basic`), `Nat.Partition.conjugate` (`TauCeti.Combinatorics.Enumerative.Partition.Conjugate`), and `Nat.Partition.IsCore` (`PaperLib.Combinatorics.Young.CorePartition`).
- Young diagrams and addable corners: `YoungDiagram`, `YoungDiagram.ofRowLensFin` (`Mathlib.Combinatorics.Young.YoungDiagram`), and `YoungDiagram.Addable` (`TauCeti.Combinatorics.Young.Addable`).
- $q$-analogues and rectangular partitions: `QAnalogue.qInt`, `QAnalogue.qFactorial`, `QAnalogue.qBinom`, `QAnalogue.qPochhammer` (`PaperLib.RingTheory.HabiroRing.QAnalogue`), and `rectPartitions` (`PaperLib.Combinatorics.Enumerative.RectangularPartition`).
- Polynomials, formal power series, and rational functions: `Polynomial`, `PowerSeries`, `MvPowerSeries (Fin 3) A`, and `RatFunc K` (`Mathlib`).

## Module Map

| Module | Contents |
|:--- |:--- |
| [`../arxiv-2407.16043.lean`](Papers/arxiv_2407_16043/) | Public umbrella exporting all 19 paper modules |
| [`PartitionStats.lean`](Papers/arxiv_2407_16043/PartitionStats.lean) | $r_s$ (`partDivCount`), $c_s$ (`sCellCount`), $\mathrm{BF}_{\alpha,\beta}$ (`bfStat`), Remark 6, `remSeq`, `posSeq`, `colPosSeq` |
| [`PartitionReduce.lean`](Papers/arxiv_2407_16043/PartitionReduce.lean) | `sReduce`, `sBlowUp`, empty-remainder involution `constOneInvolution` (Construction 1) |
| [`LastRemainderDeletion.lean`](Papers/arxiv_2407_16043/LastRemainderDeletion.lean) | Last-remainder deletion `remLast` ($\Delta_s$), Deletion Lemma (Lemma 8), Figures 1 & 4 |
| [`QBinomialIdentity.lean`](Papers/arxiv_2407_16043/QBinomialIdentity.lean) | `wmaj`, `wmajK`, $q$-hockey-stick sums (Eq. (5.5)), rectangular partition boxes |
| [`QPochhammerInverse.lean`](Papers/arxiv_2407_16043/QPochhammerInverse.lean) | Formal $q$-Pochhammer inverse series and symmetric $q$-factorial identity (Eq. (5.7)) |
| [`WeakMajorSum.lean`](Papers/arxiv_2407_16043/WeakMajorSum.lean) | Strictly increasing tuple $q$-binomial identity (Eq. (4.1)), `dDotGamma`, Eq. (4.2), Lemma 14 |
| [`RemainderDiagram.lean`](Papers/arxiv_2407_16043/RemainderDiagram.lean) | `RemainderDiagram` ($\nu^+$), `fullDiagram`, `rStat`, `cStat`, `IsCompatible`, `IsRowCompatible` |
| [`RemainderDiagramPartition.lean`](Papers/arxiv_2407_16043/RemainderDiagramPartition.lean) | `ofPartition` ($\nu^+_s(\lambda)$), Proposition 9, Lemmas 10 & 15 |
| [`RemainderDiagramBlowUp.lean`](Papers/arxiv_2407_16043/RemainderDiagramBlowUp.lean) | Blow-up insertion `blowUpInsert` ($\leftarrow_s$), `compatibleRemainderDiagramEquiv`, Figures 5 & 6 |
| [`StrictInvolution.lean`](Papers/arxiv_2407_16043/StrictInvolution.lean) | Yellow-free diagram `transpose`, `strictInvolution` (Construction 2), `lam74Dual` |
| [`RemainderReduce.lean`](Papers/arxiv_2407_16043/RemainderReduce.lean) | Weak-descent reduction `reduceStep` / `reduceDiagramEquiv` (Construction 3), `reducePartitionEquiv` (Lemma 16) |
| [`GeneralInvolution.lean`](Papers/arxiv_2407_16043/GeneralInvolution.lean) | `generalInvolution` (Construction 4), `partCount_symm` (Theorem 1), bivariate polynomial & series symmetry, $s=1$ & special cases |
| [`GeneralInvolutionBenchmarks.lean`](Papers/arxiv_2407_16043/GeneralInvolutionBenchmarks.lean) | Benchmarks for `rc.tex:279`, Example 2 / Figures 2–3 + order remark, and Figures 7–11 trace |
| [`EmptyGeneratingFunction.lean`](Papers/arxiv_2407_16043/EmptyGeneratingFunction.lean) | `partCount`, `partSeries`, `emptyPartSeries`, `coeffRC`, empty-remainder GF (Lemma 7) |
| [`GeneratingFunctions.lean`](Papers/arxiv_2407_16043/GeneratingFunctions.lean) | `bracketSeries`, Lemma 11, Lemma 12, Theorem 13 |
| [`CoefficientCombinatorial.lean`](Papers/arxiv_2407_16043/CoefficientCombinatorial.lean) | Yellow-free column/frame decomposition (Figures 12 & 15), Eq. (5.6), Figures 13–14 |
| [`CoefficientAlgebraic.lean`](Papers/arxiv_2407_16043/CoefficientAlgebraic.lean) | First (algebraic) proof of Theorem 3 (`rc.tex:1396-1472`) |
| [`CoefficientTheorem.lean`](Papers/arxiv_2407_16043/CoefficientTheorem.lean) | Second (combinatorial) proof of Theorem 3, unified polynomial/series forms, boundary cases, Corollary 4, $n=37$ example |
| [`Errata.lean`](Papers/arxiv_2407_16043/Errata.lean) | Formal counterexamples on genuine carriers for the three formalization notes |

## Paper-to-Lean Correspondence

| Source Reference (`rc.tex`) | Formalized Lean Declarations |
|:--- |:--- |
| Statistics $r_s, c_s$, $\boldsymbol{\rho}_s$, Fig. 1 (`rc.tex:230-280`) | `partDivCount`, `sCellSet`, `sCellCount`, `remSeq`, `lam6441`, `partsList_conjugate_lam6441`, `lam39`, `remSeq_four_lam39` |
| Theorem 1 (`rc.tex:282-286`) | `partCount_symm`, `card_partitions_with_remSeq_stats_symm`, `sum_partitions_with_remSeq_rc_pow_symm`, `sum_partitions_rc_pow_symm`, `swapRC_partSeries` |
| Example 2, Figs. 2–3 (`rc.tex:288-463`) & Remark (`rc.tex:1375-1381`) | `ex1Fig2_1`–`ex1Fig2_5`, `ex1Fig3_1`–`ex1Fig3_5`, `partCount_ex1_two_three`, `partCount_ex1_three_two`, `map_generalInvolution_ex1Fig2` |
| Theorem 3 (`rc.tex:487-498`, `1396-1679`) | `coefficientFormula`, `coeffRC_partSeries_algebraic`, `coeffRC_partSeries_combinatorial`, `coeffRC_partSeries_eq_coefficientFormula`, `coeffRC_partSeries_eq_qBinomInt`, `coeffRC_partSeries_eq_toPowerSeries`, `sum_range_partCount_mul_pow`, `coeffRC_partSeries_singleton_zero_zero`, `coeffRC_partSeries_nil` |
| Corollary 4 (`rc.tex:508-516`, `1681-1703`, Eq. (5.7)) | `symmetricCoefficientFormula`, `coefficientFormula_eq_symmetricCoefficientFormula`, `coefficientFormula_ratFunc_eq_symmetric`, `coefficientFormula_comm` |
| Example 5 (`rc.tex:520-534`) | `example_rem_stats`, `coefficientFormula_example_two_three`, `coefficientFormula_example_three_two`, `coeff_coefficientFormula_example_displayed`, `partCount_example_37` |
| Remark 6 (`rc.tex:536-577`) | `bfSet`, `bfStat`, `sCellCount_eq_bfStat_zero`, `lam321`, `isCore_two_lam321`, `eq_lam321_of_isCore_two`, `partDivCount_two_lam321_and_sCellCount_two_lam321` |
| Construction 1 (`rc.tex:619-624`) | `sReduce`, `sBlowUp`, `constOneInvolution`, `constOneInvolution_involutive`, `constOneInvolution_one` |
| Lemma 7 (`rc.tex:634-659`) | `emptyPartSeries_eq_one_add_formalSum`, `emptyPartSeries_eq_one_add_sum`, `coeffRC_emptyPartSeries` |
| Lemma 8, Fig. 4 (`rc.tex:674-711`) | `remLast`, `sCellCount_remLast`, `lam9753`, `lam9843`, `sCellCount_three_remLast_lam9753`, `sCellCount_three_remLast_lam9843` |
| Proposition 9, Figs. 5–6 (`rc.tex:744-805`) | `RemainderDiagram.ofPartition`, `RemainderDiagram.outer_of_strictMono_remSeq`, `lam74` |
| Lemma 10 (`rc.tex:809-821`) | `RemainderDiagram.rStat_ofPartition`, `RemainderDiagram.cStat_ofPartition_of_yellow_eq_empty` |
| Construction 2 (`rc.tex:831-838`) | `RemainderDiagram.transpose`, `RemainderDiagram.blowUpInsert`, `strictInvolution`, `lam74Dual`, `strictInvolution_four_lam74` |
| Lemma 11 (`rc.tex:842-869`) | `partSeries_eq_of_pairwise_lt` |
| Lemma 12 (`rc.tex:894-917`) | `dVec`, `dDotGamma`, `partSeries_eq_formalSum` |
| Theorem 13, Eq. (4.1), Lemma 14, Eq. (4.2) (`rc.tex:921-1024`) | `sum_strictIncTuples_pow`, `sum_dDotGamma_split_of_ge`, `pow_wmaj_mul_sum_dDotGamma`, `pow_wmaj_mul_partSeries_eq`, `partSeries_eq_theogen` |
| Figs. 7–8, Lemma 15 (`rc.tex:1033-1120`) | `RemainderDiagram.rStat_ofPartition`, `RemainderDiagram.cStat_ofPartition`, `lamFig7` |
| Construction 3, Lemma 16, Figs. 9–10 (`rc.tex:1134-1331`) | `RemainderDiagram.reduceStep`, `RemainderDiagram.unreduceStep`, `RemainderDiagram.reduceDiagramEquiv`, `RemainderDiagram.reducePartitionEquiv`, `RemainderDiagram.reducePartitionSigmaEquiv`, `muPlusFig9`, `muPlusTransFig20` |
| Construction 4, Fig. 11 (`rc.tex:1338-1373`) | `RemainderDiagram.generalDiagramEquiv`, `generalInvolution`, `generalInvolution_eq_strictInvolution`, `generalInvolution_eq_constOneInvolution`, `generalInvolution_one`, `lamFig30`, `kappaPlusFig20`, `generalInvolution_three_lamFig7` |
| Second Proof & Figs. 13–14 (`rc.tex:1474-1679`, Eq. (5.6)) | `RemainderDiagram.yellowFreeCase1Equiv`, `RemainderDiagram.yellowFreeCase2Equiv`, `RemainderDiagram.sum_yellowFreeDiagrams_pow`, `partCount_eq_card_yellowFreeDiagrams`, `lam97` |

## Verification Summary

All 19 modules and the umbrella `Papers.arxiv_2407_16043` compile cleanly with zero `sorry`s, pass `lake exe runLinter --no-build` and `lake exe module-system`, and depend only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
