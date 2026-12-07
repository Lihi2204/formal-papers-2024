# Distribution Learnability and Robustness (`arXiv:2406.17814v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of:

> Shai Ben-David, Alex Bie, Gautam Kamath, and Tosca Lechner,
> *Distribution Learnability and Robustness*,
> `arXiv:2406.17814v1` (2024).

All definitions, intermediate constructions, lemma/proposition/theorem/corollary
statements, proofs, and minor-adjustment witnesses for every compiled item in
`Arxiv_version.tex`
(38 compiled items; excluding two inactive `\remove{...}` duplicate blocks at lines
1807–1817) are formalized inside `namespace Papers.arxiv_2406_17814` under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Where data-dependent hypothesis selectors (`yatracosSelection`, `improperCellSelect`,
`approxYatracosCode`, and measurable `SampleDecoder` evaluation) require joint Giry
measurability over uncountable distribution families, the corresponding theorems
(`thm_additive_huber`, `thm_additive`, `thm_informal_additive`, `thm_general`,
`thm_informal_general`, `cor_general`, `thm_jor22_*`, `thm_approx_dp_implies_additive`,
`abhlmp_compression_implies_robust_learning`, and the additive approximate-DP conjuncts of
`thm_approx_dp_separations`/`thm_dp_theorems`) assume `[CountablyGenerated X]`, and
statements invoking `distToClass p C` (`thm_general`, `cor_general`, `thm_pure_dp_robust`,
`thm_pure_dp_robust_pure_dp`, `thm_dp_theorems`, `abhlmp_*`) assume `C.Nonempty`.
Fixed-class `thm_yatracos`, `thm_pure_dp_robust*`, and the discrete separation theorems
on `ℕ × ℕ` do not require `[CountablyGenerated X]`.

Where the preprint contains minor edge-case ambiguities or typographical slips
(parameter sign in `def:robust-learnability`, missing ceiling in `claim:Q_grealizable`,
reversed `< \delta` in `def:weak-learn`, the $\eta = 0$ endpoint in
`thm:knowncorruptionsubtractive`, unclamped grid indexing in the JOR22 adaptation proof,
vacuous `distToClass ... C` in `def_robustcompression`, and `10 / g(ε)` in the size-1
compression proof), the main modules formalize the sharp repaired statements and
[`Errata.lean`](Papers/arxiv_2406_17814/Errata.lean) commits formal witnesses and disproofs of the literal forms.
See `## Formalization Notes` below for the full record.

## Source & Attribution

- **Title**: *Distribution Learnability and Robustness*
- **Author(s)**: Shai Ben-David, Alex Bie, Gautam Kamath, Tosca Lechner
- **Copyright**: Copyright © 2024 Shai Ben-David, Alex Bie, Gautam Kamath, Tosca Lechner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.17814 (`arXiv:2406.17814v1`); arXiv stat.ML (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

### Paper Modules (`Papers.arxiv_2406_17814`)

| Module | Summary |
|---|---|
| [`../arxiv-2406.17814.lean`](Papers/arxiv_2406_17814/) | Root re-export module importing all 9 submodules. |
| [`Defs.lean`](Papers/arxiv_2406_17814/Defs.lean) | Learnability, robustness, weak learnability, differential privacy, known corruption, and compression definitions plus direct implications. |
| [`SamplingKernels.lean`](Papers/arxiv_2406_17814/SamplingKernels.lean) | Measure-preserving sample splits, finite product kernels, two-stage selection kernels, and Bernoulli-mixture clean-subsample couplings. |
| [`AdditiveAndGeneral.lean`](Papers/arxiv_2406_17814/AdditiveAndGeneral.lean) | Chernoff bounds, Yatracos selection, realizable implies additive `3`-robust / Huber `2`-robust (`thm:additive`), and subtractive `α`-robust implies `(2 * α + 4)`-robust (`thm:general`). |
| [`LowerBound.lean`](Papers/arxiv_2406_17814/LowerBound.lean) | Class `Q_g`, realizable sample-complexity upper bound (`claim:Q_grealizable`), Lechner–Ben-David packing lower bound (`lemma:lowerbound`), and realizable-vs-subtractive/agnostic separations. |
| [`SampleCompression.lean`](Papers/arxiv_2406_17814/SampleCompression.lean) | ABHLMP20 Theorem 4.5 (robust and realizable compression imply learning) and the size-1 realizable compression scheme for `Q_g` separating realizable and robust compression. |
| [`KnownCorruption.lean`](Papers/arxiv_2406_17814/KnownCorruption.lean) | JOR22 known-to-unknown corruption reductions, the known-corruption subtractive impossibility theorem (`thm:knowncorruptionsubtractive`), and `cor:general`. |
| [`Privacy.lean`](Papers/arxiv_2406_17814/Privacy.lean) | Packing lower bound (`prop:packing`), pure DP implies pure DP `3`-robustness (`thm:pure-dp->?`, `thm:pure-dp->robust-pure-dp`), stability histogram (`prop:dp-hist`), and approximate DP separation. |
| [`Errata.lean`](Papers/arxiv_2406_17814/Errata.lean) | Formal standard-Lean-axioms witnesses and disproofs for the 7 minor statement discrepancies documented under `## Formalization Notes`. |
| [`Witnesses.lean`](Papers/arxiv_2406_17814/Witnesses.lean) | Unconditional non-degenerate two-point benchmark witnesses for pure DP learnability, total-variation packings, and robust sample compression. |

### Supporting Reusable `PaperLib` Modules

- `PaperLib.Statistics.Robust.YatracosSelection`: measurable Yatracos schema-matrix
  hypothesis selector (`yatracosSelection`, `yatracosSelection_tvDist_confidence`).
- `PaperLib.Statistics.Robust.FiniteHypothesisSelection`: improper cellular density
  hypothesis selector (`improperCellSelect`, `improperCellSelect_tvDist_confidence`)
  achieving factor `2` used in `thm:general` and `cor:general`.
- `PaperLib.InformationTheory.DifferentialPrivacy.StabilityHistogram`: stability-based
  private histogram mechanism (`stabilityHistogram`, `isDifferentiallyPrivate_stabilityHistogram`,
  `stabilityHistogram_accuracy_ge`) used in `prop:dp-hist` and `thm:approx-dp->?`.

## Source Correspondence

All 38 compiled source items in `Arxiv_version.tex` (excluding the two uncompiled
`\remove{...}` duplicates at lines 1807–1817) are accounted for below:

| Source Item | Location | Lean 4 Declarations | Module |
|---|---|---|---|
| Definition (Learnability) | `L146-150` | `IsRealizablyLearnableWith`, `IsRealizablyLearnable` | [`Defs.lean`](Papers/arxiv_2406_17814/Defs.lean) |
| Definition (`def:robust-learnability`) | `L158-166` | `IsAlphaRobustlyLearnable`, `IsRobustlyLearnable`; `literalRobustNonpos_witness` | [`Defs.lean`](Papers/arxiv_2406_17814/Defs.lean), [`Errata.lean`](Papers/arxiv_2406_17814/Errata.lean) |
| Definition (Additively robust / Huber) | `L171-178` | `IsAlphaAdditivelyRobustlyLearnable`, `IsAdditivelyRobustlyLearnable`, `IsAlphaHuberAdditivelyRobustlyLearnable`, `.huber`, `.additive` | [`Defs.lean`](Papers/arxiv_2406_17814/Defs.lean) |
| Definition (Subtractive robust + implications) | `L180-192` | `IsAlphaSubtractivelyRobustlyLearnable`, `IsSubtractivelyRobustlyLearnable`, `.additive`, `.subtractive`, `.realizable` | [`Defs.lean`](Papers/arxiv_2406_17814/Defs.lean) |
| `thm:informal:realizable-/->robust` | `L215-217` | `thm_informal_realizable_not_robust` | [`LowerBound.lean`](Papers/arxiv_2406_17814/LowerBound.lean) |
| `thm:informal:realizable-/->subtractive` | `L221-223` | `thm_informal_realizable_not_subtractive` | [`LowerBound.lean`](Papers/arxiv_2406_17814/LowerBound.lean) |
| `thm:informal:additive` | `L246-249` | `thm_informal_additive` | [`AdditiveAndGeneral.lean`](Papers/arxiv_2406_17814/AdditiveAndGeneral.lean) |
| `thm:informal:general` | `L274-276` | `thm_informal_general` | [`AdditiveAndGeneral.lean`](Papers/arxiv_2406_17814/AdditiveAndGeneral.lean) |
| `thm:compression` | `L282-285` | `thm_compression` | [`SampleCompression.lean`](Papers/arxiv_2406_17814/SampleCompression.lean) |
| `thm:dp-theorems` | `L293-304` | `thm_dp_theorems` | [`Privacy.lean`](Papers/arxiv_2406_17814/Privacy.lean) |
| `thm:realizable-/->subtractive` | `L411-417` | `thm_realizable_not_subtractive` | [`LowerBound.lean`](Papers/arxiv_2406_17814/LowerBound.lean) |
| `thm:realizable-/->agnostic` | `L419-425` | `thm_realizable_not_agnostic` | [`LowerBound.lean`](Papers/arxiv_2406_17814/LowerBound.lean) |
| `claim:Q_grealizable` | `L449-454` | `claim_Q_grealizable`, `Q_g_isRealizablyLearnable`; `literalClaimQgRealizable_false` | [`LowerBound.lean`](Papers/arxiv_2406_17814/LowerBound.lean), [`Errata.lean`](Papers/arxiv_2406_17814/Errata.lean) |
| `claim:Q_grobust` | `L506-509` | `claim_Q_grobust` | [`LowerBound.lean`](Papers/arxiv_2406_17814/LowerBound.lean) |
| `lemma:lowerbound` (Lechner–Ben-David Lemma 3) | `L575-578` | `lemma_lowerbound`, `lechnerClass` | [`LowerBound.lean`](Papers/arxiv_2406_17814/LowerBound.lean) |
| `def:weak-learn` (+ implication `L586`) | `L581-586` | `IsWeaklyLearnable`, `IsRealizablyLearnable.weaklyLearnable`; `literalWeakLearn_erratum` | [`Defs.lean`](Papers/arxiv_2406_17814/Defs.lean), [`Errata.lean`](Papers/arxiv_2406_17814/Errata.lean) |
| Claim (Known-corruption `Q_g`) | `L640-642` | `knownCorrG`, `claim_known_corruption_Q_g`; `literalKnownCorrSubtractive_neg_false` | [`KnownCorruption.lean`](Papers/arxiv_2406_17814/KnownCorruption.lean), [`Errata.lean`](Papers/arxiv_2406_17814/Errata.lean) |
| `thm:additive` | `L721-726` | `thm_additive`, `thm_additive_huber` | [`AdditiveAndGeneral.lean`](Papers/arxiv_2406_17814/AdditiveAndGeneral.lean) |
| `thm:general` | `L752-755` | `thm_general` | [`AdditiveAndGeneral.lean`](Papers/arxiv_2406_17814/AdditiveAndGeneral.lean) |
| `thm:compression2` | `L1120-1123` | `thm_compression2`, `qG_compression_separation` | [`SampleCompression.lean`](Papers/arxiv_2406_17814/SampleCompression.lean) |
| Definition (Differential Privacy) | `L1142-1148` | `InformationTheory.IsDifferentiallyPrivate` (canonical upstream carrier) | [`Defs.lean`](Papers/arxiv_2406_17814/Defs.lean), [`Privacy.lean`](Papers/arxiv_2406_17814/Privacy.lean) |
| Definition (DP learnable class) | `L1150-1161` | `IsApproxDPLearnable`, `IsPureDPLearnable`, `IsPureDPAlphaRobustlyLearnable` | [`Defs.lean`](Papers/arxiv_2406_17814/Defs.lean) |
| `thm:approx-dp->?` | `L1164-1170` | `thm_approx_dp_separations`, `thm_approx_dp_implies_additive`, `qG_isApproxDPLearnable` | [`Privacy.lean`](Papers/arxiv_2406_17814/Privacy.lean) |
| `thm:pure-dp->?` | `L1182-1184` | `thm_pure_dp_robust` | [`Privacy.lean`](Papers/arxiv_2406_17814/Privacy.lean) |
| `prop:packing` | `L1188-1195` | `IsTvPacking`, `IsTvPacking.card_le_of_dp`, `prop_packing` | [`Privacy.lean`](Papers/arxiv_2406_17814/Privacy.lean) |
| `thm:pure-dp->robust-pure-dp` | `L1217-1219` | `thm_pure_dp_robust_pure_dp` | [`Privacy.lean`](Papers/arxiv_2406_17814/Privacy.lean) |
| `prop:dp-hist` | `L1224-1233` | `stabilityHistogramKernel`, `prop_dp_hist` (backed by `stabilityHistogram`) | [`Privacy.lean`](Papers/arxiv_2406_17814/Privacy.lean) |
| `thm:yatracos` | `L1286-1296` | `thm_yatracos` (backed by `yatracosSelection`) | [`AdditiveAndGeneral.lean`](Papers/arxiv_2406_17814/AdditiveAndGeneral.lean) |
| `prop:chernoff` | `L1299-1301` | `prop_chernoff`, `prop_chernoff_bernoulli_pi` | [`AdditiveAndGeneral.lean`](Papers/arxiv_2406_17814/AdditiveAndGeneral.lean) |
| `def:knowncorruption` (+ implications) | `L1307-1320` | `IsKnownRobustlyLearnable`, `IsKnownAdditivelyRobustlyLearnable`, `IsKnownSubtractivelyRobustlyLearnable`, `.knownRobust`, `.knownAdditive`, `.knownSubtractive` | [`Defs.lean`](Papers/arxiv_2406_17814/Defs.lean) |
| Theorem (Adaptation from JOR22) | `L1326-1333` | `thm_jor22_robust`, `thm_jor22_additive`, `thm_jor22_subtractive`; `literalJor22_grid_and_empty_erratum` | [`KnownCorruption.lean`](Papers/arxiv_2406_17814/KnownCorruption.lean), [`Errata.lean`](Papers/arxiv_2406_17814/Errata.lean) |
| `thm:knowncorruptionsubtractive` | `L1353-1356` | `thm_known_corruption_subtractive`; `literalKnownCorrSubtractive_zero_endpoint` | [`KnownCorruption.lean`](Papers/arxiv_2406_17814/KnownCorruption.lean), [`Errata.lean`](Papers/arxiv_2406_17814/Errata.lean) |
| `cor:general` | `L1360-1362` | `cor_general` | [`KnownCorruption.lean`](Papers/arxiv_2406_17814/KnownCorruption.lean) |
| Claim (Appendix known-corruption `Q_g`) | `L1375-1377` | `claim_known_corruption_Q_g`; `literalKnownCorrSubtractive_neg_false` | [`KnownCorruption.lean`](Papers/arxiv_2406_17814/KnownCorruption.lean), [`Errata.lean`](Papers/arxiv_2406_17814/Errata.lean) |
| Definition (decoder) | `L1888-1892` | `SampleDecoder`, `SampleDecoder.IsProper` | [`Defs.lean`](Papers/arxiv_2406_17814/Defs.lean) |
| `def_robustcompression` | `L1896-1904` | `HasRobustCompressionWith`, `HasRealizableCompressionWith`, `HasRealizableCompression`, `HasAlphaRobustCompression`; `literalRobustCompression_breaks_abhlmp` | [`Defs.lean`](Papers/arxiv_2406_17814/Defs.lean), [`SampleCompression.lean`](Papers/arxiv_2406_17814/SampleCompression.lean), [`Errata.lean`](Papers/arxiv_2406_17814/Errata.lean) |
| Theorem (ABHLMP20 Theorem 4.5) | `L1909-1925` | `abhlmp_compression_implies_robust_learning`, `abhlmp_realizable_compression_implies_learning`, `abhlmp_discrete_compression_implies_robust_learning` | [`SampleCompression.lean`](Papers/arxiv_2406_17814/SampleCompression.lean) |
| Theorem (`Q_g` size-1 compression) | `L1927-1945` | `qGCompressionDecoder`, `qG_hasSizeOneRealizableCompression`, `qG_hasRealizableCompression`; `literalSizeOneCompression_inv_g_false` | [`SampleCompression.lean`](Papers/arxiv_2406_17814/SampleCompression.lean), [`Errata.lean`](Papers/arxiv_2406_17814/Errata.lean) |

*Note on uncompiled macros and prose remarks*: The duplicate definitions inside
`\remove{...}` at `Arxiv_version.tex:1807-1817` do not compile into the PDF and are
omitted. The prose adaptive-adversary discussion (`L326-333`) and conclusion/open
questions (`L1265-1267`, footnotes at `L321`) contain no new numbered theorems beyond the
formalized results above.

## Formalization Notes

Seven minor statement and proof discrepancies were identified in `Arxiv_version.tex`
(`arXiv:2406.17814v1`). Each is a minor repairable edge case or typographical slip; each
has a sharp formal repair in the main modules together with a standard Lean axioms witness
or disproof in [`Errata.lean`](Papers/arxiv_2406_17814/Errata.lean).

### 1. Robust Learnability Parameter Sign and Nonemptiness (`def:robust-learnability`, `Arxiv_version.tex:158-166`)

- **Source statement (`Arxiv_version.tex:161, 165`)**:
  Line 161 omits the right argument in `\min\{\dtv(p,): p' \in \mathcal{C}\}`, and
  line 165 defines a class $\mathcal{C}$ to be robustly learnable if *"there is
  $\alpha \in \mathbb{R}$ such that $\mathcal{C}$ is $\alpha$-robustly learnable"*,
  even though line 159 restricts $\alpha$-robust learnability to $\alpha > 0$.
- **Literal obstruction**: For any nonempty class $\mathcal{C}$ (for example,
  $\mathcal{C} = \{\delta_{(0,0)}\}$), $\alpha$-robust learnability fails for every
  $\alpha \le 0$: at $\alpha < 0$, taking a point-mass $p$ outside $\mathcal{C}$ makes
  $\alpha \cdot \dtv(p, \mathcal{C}) + \varepsilon < 0$ for small $\varepsilon$, while
  at $\alpha = 0$, taking $\mathcal{C} = \{\delta_{(0,0)}\}$ yields
  $\alpha \cdot \dtv(p, \mathcal{C}) + \varepsilon = \varepsilon$ for every $p$, which
  violates the lower bound `lemma:lowerbound` on the Lechner–Ben-David class at arbitrary
  sample size. Likewise, $\mathcal{C} = \emptyset$ makes `distToClass` vacuous.
- **Formal witness**: `Papers.arxiv_2406_17814.literalRobustNonpos_witness`
  ([`Errata.lean`](Papers/arxiv_2406_17814/Errata.lean)) proves that $C = \{\delta_{(0,0)}\}$ is $1$-robustly
  learnable yet fails `IsAlphaRobustlyLearnable C α` for all $\alpha \le 0$.
- **Repair used**: [`Defs.lean`](Papers/arxiv_2406_17814/Defs.lean) restores $p'$ in `distToClass`, requires
  `C.Nonempty` in `IsAlphaRobustlyLearnable`, and requires `0 < α` in
  `IsRobustlyLearnable` (`Arxiv_version.tex:159`).

### 2. Missing Ceiling and `j = 0` Indexing in `claim:Q_grealizable` (`Arxiv_version.tex:449-454`, `414`, `422`)

- **Source statement (`Arxiv_version.tex:442-454, 414, 422`)**:
  The construction indexes $j \in \mathbb{N}$ in $q_{i,j,k}$ (`L443`), requiring
  $j \ge 1$ and $k \ge j$ so that $1/j$ and $1/j - 1/k$ are well-defined probabilities, and
  states the realizable sample complexity upper bound as
  $n_{\mathcal{Q}_g}^{re}(\varepsilon, \delta) \le \log(1/\delta) g(1/\varepsilon)$
  without a ceiling or floor.
- **Literal obstruction**: When $\log(1/\delta) g(\lfloor 1/\varepsilon \rfloor) < 1$
  (for example, $g(t) = t^2$, $\varepsilon = 5/9$, $\delta = 1/2$), taking the integer
  sample count $n = \lfloor \log(1/\delta) g(\lfloor 1/\varepsilon \rfloor) \rfloor = 0$
  leaves any learner blind to the input distribution and unable to distinguish five
  mutually distant distributions $q_{i,1,1} = \delta_{(i,4)}$ ($i \in \{0,\dots,4\}$)
  within TV radius $5/9$ at confidence $1/2$.
- **Formal disproof**: `Papers.arxiv_2406_17814.literalClaimQgRealizable_false`
  ([`Errata.lean`](Papers/arxiv_2406_17814/Errata.lean)).
- **Repair used**: [`LowerBound.lean`](Papers/arxiv_2406_17814/LowerBound.lean) indexes `Q_g g` over $j \ge 1$
  (with $j \le g(j)$) and proves `claim_Q_grealizable`, `thm_realizable_not_subtractive`,
  and `thm_realizable_not_agnostic` with the integer sample complexity bound
  $\lceil \log(1/\delta) \, g(\lfloor 1/\varepsilon \rfloor) \rceil$.

### 3. Inequality Direction in Weak Learnability (`def:weak-learn`, `Arxiv_version.tex:581-585`)

- **Source statement (`Arxiv_version.tex:584`)**:
  Definition `def:weak-learn` writes
  $\mathbb{P}_{S \sim p^n}[\dtv(\mathcal{A}(S), p) \le \varepsilon] < \delta$
  instead of $\ge 1 - \delta$.
- **Literal obstruction**: With `< \delta`, any bogus constant learner (such as always
  outputting $\delta_{(1,0)}$ on $\mathcal{C} = \{\delta_{(0,0)}\}$) trivially satisfies
  the inequality with success probability $0 < \delta$, whereas every genuine realizable
  learner violates $< \delta$ at $\delta = 1/3$ (since $1 - 1/3 \ge 1/3$).
- **Formal witness**: `Papers.arxiv_2406_17814.IsWeaklyLearnableLiteral` and
  `Papers.arxiv_2406_17814.literalWeakLearn_erratum`
  ([`Errata.lean`](Papers/arxiv_2406_17814/Errata.lean)).
- **Repair used**: [`Defs.lean`](Papers/arxiv_2406_17814/Defs.lean) defines `IsWeaklyLearnable` with success
  probability at least $1 - \delta$, matching `IsRealizablyLearnable.weaklyLearnable`
  (`Arxiv_version.tex:586`).

### 4. Lower Endpoint $\eta = 0$ and Integer Multiplier in Known-Corruption Separation (`thm:knowncorruptionsubtractive`, `Arxiv_version.tex:640-645`, `1353-1356`, `1375-1380`)

- **Source statement (`Arxiv_version.tex:641, 1355, 1376`)**:
  States that for every $\alpha > 0$, the constructed realizably learnable class
  $\mathcal{Q}_g$ is not $\eta$-subtractively $\alpha$-robustly learnable *"for any
  $0 \le \eta \le \frac{1}{16\alpha}$"*; the proof (`L644-645`, `L1379-1380`) defines
  $g(t) = 32 \alpha t^2$ as a map $\mathbb{N} \to \mathbb{N}$ and asserts that for every
  $0 \le \eta \le \frac{1}{16\alpha}$ there exists $j$ with
  $\frac{j}{g(j)} \le \eta \le \frac{1}{16\alpha j}$.
- **Literal obstruction**: At $\eta = 0$, $\eta$-subtractive $\alpha$-robust
  learnability collapses to realizable learnability (since $0 \cdot q + (1 - 0) p = p$),
  and $\mathcal{Q}_g$ *is* realizably learnable; moreover, for $g : \mathbb{N} \to \mathbb{N}$,
  $32 \alpha$ need not be an integer and $j / g(j) > 0$ can never be $\le 0$.
- **Formal disproofs**: `Papers.arxiv_2406_17814.literalKnownCorrSubtractive_zero_endpoint`
  and `Papers.arxiv_2406_17814.literalKnownCorrSubtractive_neg_false`
  ([`Errata.lean`](Papers/arxiv_2406_17814/Errata.lean)).
- **Repair used**: [`KnownCorruption.lean`](Papers/arxiv_2406_17814/KnownCorruption.lean) uses the integer-valued
  function `knownCorrG α t = max 1 ⌈32 * α⌉₊ * t ^ 2` and restricts the non-robustness
  range in `claim_known_corruption_Q_g` and `thm_known_corruption_subtractive` to
  $0 < \eta \le \frac{1}{16\alpha}$.

### 5. JOR22 Known-to-Unknown Corruption Adaptation Proof (`Arxiv_version.tex:1326-1344`)

- **Source statement & proof (`Arxiv_version.tex:1326-1344`)**:
  In the proof of the adaptation from `JainOR22`:
  - Lines 1338, 1341, 1344 define the candidate set $\mathcal{H}$ over
    $i \in [\lceil 4\alpha/\varepsilon \rceil]$ rather than $\{0, \dots, \lceil 8\alpha/\varepsilon \rceil\}$;
  - Lines 1340 and 1343 write $\eta < \frac{8j\alpha}{\varepsilon}$ instead of
    $\eta \le \frac{j\varepsilon}{8\alpha}$ (and line 1337 writes $\alpha \lceil \frac{j\varepsilon}{8\alpha} \rceil$),
    and at $j = \lceil 8\alpha/\varepsilon \rceil$,
    the grid value $j\varepsilon / (8\alpha)$ can be $\ge 1$ (outside the known-corruption
    domain $(0, 1)$);
  - Part 1 (`L1329`) requires $\mathcal{C} \neq \emptyset$ so `distToClass` is non-vacuous
    in `IsAlphaRobustlyLearnable`.
- **Formal witness**: `Papers.arxiv_2406_17814.literalJor22_grid_and_empty_erratum`
  ([`Errata.lean`](Papers/arxiv_2406_17814/Errata.lean)) exhibits $\alpha = 1, \varepsilon = 1/2$ where
  $\lceil 8\alpha/\varepsilon \rceil \cdot \varepsilon / (8\alpha) = 1$ and
  $\lceil 4\alpha/\varepsilon \rceil < \lceil 8\alpha/\varepsilon \rceil$, and shows that
  $\emptyset$ is $(\eta, 1)$-subtractively robustly learnable vacuously while failing
  `IsAlphaRobustlyLearnable ∅ 3`.
- **Repair used**: [`KnownCorruption.lean`](Papers/arxiv_2406_17814/KnownCorruption.lean) uses a finite grid
  `jor22Grid α ε` strictly inside $(0, 1)$ covering $[0, 1/2)$, handling $\eta \ge 1/2$
  by the trivial `learnsDist_of_one_le` bound $1 \le 3\alpha \eta + \varepsilon$ (since
  $\alpha \ge 1$).

### 6. Robust Sample Compression Guarantee (`def_robustcompression`, `Arxiv_version.tex:1896-1904`)

- **Source statement (`Arxiv_version.tex:1902`)**:
  The quoted condition in `def_robustcompression` requires
  $\dtv(\mathcal{J}(L, B), \mathcal{C}) \le r + \varepsilon$ for a decoder
  $\mathcal{J}$ outputting elements of $\mathcal{C}$.
- **Literal obstruction**: Since $\mathcal{J}$ can pick any distribution in $\mathcal{C}$
  (or even with $\mathcal{C}$ replaced by $p$, if the bound stays fixed at $r + \varepsilon$
  rather than $\dtv(p, q) + \varepsilon$), taking $q_0 \in \mathcal{Q}_g$, $r = 1$, and
  constant decoder $\mathcal{J} \equiv q_0$ makes $\dtv(\mathcal{J}(L,B), \mathcal{C}) = 0 \le 1 + \varepsilon$
  and even $\dtv(\mathcal{J}(L,B), p) \le 1 \le 1 + \varepsilon$ with message size $0$,
  which would falsely make $\mathcal{Q}_g$ $3$-robustly learnable via ABHLMP20 Theorem 4.5.
- **Formal disproof**: `Papers.arxiv_2406_17814.HasRobustCompressionWithLiteralDistToClass`,
  `Papers.arxiv_2406_17814.HasRobustCompressionWithFixedRadius`, and
  `Papers.arxiv_2406_17814.literalRobustCompression_breaks_abhlmp`
  ([`Errata.lean`](Papers/arxiv_2406_17814/Errata.lean)).
- **Repair used**: [`Defs.lean`](Papers/arxiv_2406_17814/Defs.lean) defines `HasRobustCompressionWith` with
  `probTvDist (J.decode L B) p ≤ probTvDist p q + ε`, matching the informal specification
  at `Arxiv_version.tex:1118` and enabling the complete proof of ABHLMP20 Theorem 4.5 in
  [`SampleCompression.lean`](Papers/arxiv_2406_17814/SampleCompression.lean).

### 7. Size-1 Compression Sample Count (`Arxiv_version.tex:1927-1945`)

- **Source proof (`Arxiv_version.tex:1931`)**:
  Sets $n(\varepsilon) = 10 / g(\varepsilon)$ in proving that $\mathcal{Q}_g$ has a
  size-$1$ realizable compression scheme.
- **Literal obstruction**: As $g$ grows, $10 / g(\lfloor 1/\varepsilon \rfloor)$ shrinks
  to $0$ (e.g., for $g(t) = t^2$ at $\varepsilon = 1/5$, $n(\varepsilon) = 0$), so a decoder
  receiving the empty list $L = []$ cannot distinguish $\delta_{(0,4)}$ from $\delta_{(1,4)}$
  in $\mathcal{Q}_g$.
- **Formal disproof**: `Papers.arxiv_2406_17814.literalSizeOneCompression_inv_g_false`
  ([`Errata.lean`](Papers/arxiv_2406_17814/Errata.lean)).
- **Repair used**: [`SampleCompression.lean`](Papers/arxiv_2406_17814/SampleCompression.lean) proves
  `qG_hasSizeOneRealizableCompression` with sample count
  $\max(1, \lceil \log 3 \cdot g(\lfloor 1/\varepsilon \rfloor) \rceil)$.

### 8. Measurability and Nonemptiness Standing Hypotheses

- **Countably generated measurable space (`[CountablyGenerated X]`)**:
  The two-stage sample-split algorithms (`thm_additive_huber`, `thm_additive`,
  `thm_informal_additive`, `thm_general`, `thm_informal_general`, `cor_general`,
  `thm_jor22_*`, `thm_approx_dp_implies_additive`, `abhlmp_compression_implies_robust_learning`,
  and the additive approximate-DP conjuncts of `thm_approx_dp_separations`/`thm_dp_theorems`)
  apply Yatracos or cellular-density selection to a sample-dependent finite candidate list
  generated in stage 1. Formalizing those selectors as Markov kernels into
  `ProbabilityMeasure X` equipped with the Giry $\sigma$-algebra uses joint measurability of
  total variation (`CountablyGenerated X` via `PaperLib.Statistics.Robust.YatracosSelection`
  and `FiniteHypothesisSelection`). Fixed-class `thm_yatracos`, `thm_pure_dp_robust`,
  `thm_pure_dp_robust_pure_dp`, and the discrete separation theorems on `ℕ × ℕ` hold on
  arbitrary `[MeasurableSpace X]` without `[CountablyGenerated X]`.
- **Class nonemptiness (`C.Nonempty`)**:
  In Lean, `distToClass p C = sInf ((fun q ↦ probTvDist p q) '' C)` collapses to `0` on `∅`
  (`Real.sInf_empty`), so theorems converting another guarantee into agnostic robustness
  (`thm_general`, `cor_general`, `thm_pure_dp_robust`, `thm_pure_dp_robust_pure_dp`,
  `thm_dp_theorems`, `abhlmp_*`, and `thm_jor22_robust`) include `C.Nonempty` (matching the
  non-vacuity check in item 5).

### Minor Typographical Notes (No Semantic Change)

- **`Arxiv_version.tex:1198-1200` (`thm:pure-dp->?` proof)**: Reads *"Let $\alpha, \beta > 0$"*
  (intended $(\alpha, \beta) \in (0, 1)^2$ as in `thm:pure-dp->?` and DP learnability) and
  writes $\exp(m)$ on `L1200` for the sample count $n$ defined on `L1198`.
- **`Arxiv_version.tex:1288` (`thm:yatracos`)**: Reads *"for any $(\alpha,\beta) \in (0,1)^2$"*
  before using $(\epsilon, \delta)$ in the formula and confidence statement.
- **`Arxiv_version.tex:1309` (`def:knowncorruption`)**: Writes *"$0 \le \eta \le$"* with the
  upper bound `1` omitted (`L1312-1313` write $0 \le \eta \le 1$).
- **`Arxiv_version.tex:1337, 1340, 1343`**: Algebraic typesetting slips in the JOR22 error
  expansion ($\alpha \lceil \frac{j\varepsilon}{8\alpha} \rceil + \frac{\varepsilon}{8\alpha} \le
  \alpha(\eta + \frac{\varepsilon}{8\alpha}) \frac{\varepsilon}{8\alpha}$ for
  $\alpha \frac{j\varepsilon}{8\alpha} + \frac{\varepsilon}{8\alpha} \le
  \alpha(\eta + \frac{\varepsilon}{8\alpha}) + \frac{\varepsilon}{8\alpha}$).
