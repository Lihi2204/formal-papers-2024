# On Continuum Real Trees of Circle Maps and Their Graphs (`arXiv:2401.08479`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On continuum real trees of circle maps and their graphs* by Maik Gröger
and Sascha Troscheit (`arXiv:2401.08479`), linking the fractal box-counting geometry of the
continuum real tree $\mathcal{T}(f)$ of a continuous circle map $f \in C(\mathbb{S}^1)$ to the
$p$-variation and discretised variation contents of $f$ and to the graph box-counting dimension
under homeomorphic time changes.

## Source & Attribution

- **Title**: *On continuum real trees of circle maps and their graphs*
- **Author(s)**: Maik Gröger, Sascha Troscheit
- **Copyright**: Copyright © 2024 Maik Gröger, Sascha Troscheit (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.08479 (`arXiv:2401.08479v1`); arXiv math.CA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem in this formalization — including Picard's theorem
  (Theorem 3.1), the variation-content equivalence theory (Section 4), the time-change
  variational principle (Theorem 5.3), the modified-box lower bound
  (Corollary 5.4), Section 6 examples, and all counterexample witnesses — is proved
  strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
  `sorry`s and zero external axiomatic pillars.
- **Coverage**: The compiled mathematical definitions, lemmas, propositions, theorems,
  corollaries, remarks, and Example 6.1 in `ContinuumTreeDuals.tex`
  (`arXiv:2401.08479v1`) are formalized inside `namespace Papers.arxiv_2401_08479` (together with
  the general modified upper box dimension library in `PaperLib.Topology.MetricSpace.ModifiedBoxDimension`),
  with localized source formula discrepancies repaired and witnessed as documented in
  [Formalization Notes](#formalization-notes). Illustrative introductory figures (`ExcursionFunct.png`,
  `ColoredTree.png`, `Brownian.png`, `longtree.png`), stochastic Brownian CRT motivation in
  Section 1, and commented-out draft notes in the TeX source are outside the proved theorem scope.
- **Variation-index convention (`[1, ∞]` vs `ℝ≥0∞`)**: The paper defines $I(f)$,
  $\overline{I}(f)$, and $\underline{I}(f)$ as $\sup\{p \ge 1 \mid \dots = \infty\}$ in
  $[1, \infty]$ (where $\sup \emptyset = 1$), whereas in `ℝ≥0∞` the supremum of the empty set is
  `0`. Accordingly, `variationIndex f`, `upperVariationIndex f`, and `lowerVariationIndex f` return
  `0` for finite-variation maps such as `tentCircle` ($V^1 = 1$), so the general identities hold
  with `max 1 (variationIndex f)` (and directly with `variationIndex f` whenever
  `circlePVariation 1 f = ⊤`, and analogously for `upperVariationIndex`, `lowerVariationIndex`, and
  `intervalVariationIndex`).
- **Statement discrepancies**: Five localized discrepancies in formulas, proof steps, or
  intermediate displays are documented in [Formalization Notes](#formalization-notes), each backed by a compiling
  Lean counterexample under standard Lean axioms and, where applicable, the sharp repaired theorem.

## Main Results

- **Picard's theorem (Theorem 3.1)**: `picard_upperBoxDim_eq_variationIndex`
  (and `picard_upperBoxDim_eq_max_one_variationIndex`) in
  `Papers/arxiv_2401_08479/PicardTheorem.lean`, proved via compactness of fixed-cardinality
  partitions and the Zig-Zag Lemma (`exists_zigzag_maxPartition`, Lemma 3.2).
- **Discretised $(p, r)$-variation and variation contents (Section 4)**:
  `upperVariationIndex_eq_ePVariationIndex` (Lemma 4.5),
  `comparable_separatedCardNumber_discretisedPVariation`,
  `comparable_diamCoveringNumber_discretisedPVariation`, and
  `lowerBoxDim_circleTree_eq_max_one_lowerVariationIndex` (Proposition 4.6, with exact
  scale $r$ on the LHS and repaired $4^p$/$8^p$ upper-bound factors in Eq. (4.4)),
  `doubling_comparable_separatedCardNumber` / `doubling_comparable_diamCoveringNumber`
  (Corollary 4.7, instantiated on `tentCircle` in `witness_tentCircle_doubling`),
  and scale-$r/4$ quasi-subadditivity (`discretisedPVariation_add_le`,
  `upperVariationContent_add_le`, Eq. (4.6)).
- **Graph dimension variational principle (Section 5)**:
  `upperBoxDim_circleGraph_le_variationIndex` (Proposition 5.2),
  `exists_timeChange_upperBoxDim_circleGraph_eq` and `upperBoxDim_circleTree_eq_iSup_timeChange`
  (Theorem 5.3), and
  `exists_timeChange_modifiedUpperBoxDim_le_upperBoxDim_circleGraph` (Corollary 5.4).
- **Example 6.1 & joint non-vacuity (`Papers/arxiv_2401_08479/Examples.lean`)**: `zigZagCircle`
  satisfies $0 < \overline{V}^p(f_p) = 2^{1+p}/(2^p - 2) < V^p(f_p) = \infty$ and $I(f_p) = p$ for
  $p > 1$, with finite-$k$ evaluations (`discretisedPVariationOn_zpow_zigZagReal`,
  `discretisedPVariationOn_zpow_zigZagReal_of_isNat_rpow`, `discretisedPVariation_half_zigZagCircle_two`)
  and concrete witness `witness_zigZagTwo_joint` at $p = 2$.

## Section-to-Module Map

| Source section / result | Lean module | Main declarations (`Papers.arxiv_2401_08479`) |
| :--- | :--- | :--- |
| §2–§2.1, Defs. 2.1–2.3, $\mathcal{T}(f)$, time change, Prop. 2.6(1) | `Papers/arxiv_2401_08479/CircleExcursion.lean` | `IsExcursion`, `circleExcursion`, `CircleTree`, `circleTreeProj`, `contourTree_cyclicShift_isometry`, `circleTree_timeChange_isometry`, `holder_circlePVariation_invariant` |
| §2.1, Defs. 2.4–2.5 ($V^p(f)$, $I(f)$), Prop. 2.6(2) | `Papers/arxiv_2401_08479/HolderTimeChange.lean` | `circlePVariation`, `variationIndex`, `circlePVariation_pos_of_nontrivial`, `holder_timeChange_exists` |
| §2.2, Def. 2.7, Props. 2.8 & 2.9 (counting functions & Minkowski content) | `Papers/arxiv_2401_08479/BoxDimEquiv.lean` | `openBallCoveringNumber`, `separatedCardNumber`, `disjointClosedBallNumber`, `boxDim_counting_chain`, `upperBoxDim_eq_sInf_limsup_thickening`, `lowerBoxDim_eq_sInf_liminf_thickening` |
| §3, $V_M^p(f)$, Lemma 3.2 | `Papers/arxiv_2401_08479/MaxPartitionZigZag.lean` | `maxPartitionPVariation`, `IsMaxPartitionPVariation`, `exists_isMaxPartitionPVariation`, `exists_zigzag_maxPartition` |
| §3, Theorem 3.1 | `Papers/arxiv_2401_08479/PicardTheorem.lean` | `one_le_upperBoxDim_circleTree_univ`, `picard_upperBoxDim_eq_max_one_variationIndex`, `picard_upperBoxDim_eq_variationIndex` |
| §4, Defs. 4.1–4.2, Lemma 4.3, Prop. 4.4, Lemma 4.5 | `Papers/arxiv_2401_08479/VariationContent.lean` | `discretisedStepCount`, `discretisedPVariation`, `upperVariationContent`, `lowerVariationContent`, `upperVariationIndex`, `lowerVariationIndex`, `upperVariationContent_lt_top_bound`, `upperVariationIndex_eq_ePVariationIndex` |
| §4, Remark on quasi-subadditivity (Eq. (4.6)) | `Papers/arxiv_2401_08479/QuasiSubadditivity.lean` | `discretisedPVariationOn_add_le`, `upperVariationContentOn_add_le`, `discretisedPVariation_add_le`, `upperVariationContent_add_le` |
| §4, Prop. 4.6 (Eqs. (4.4)–(4.5)), Cor. 4.7 | `Papers/arxiv_2401_08479/TreeVariationEquiv.lean` | `comparable_separatedCardNumber_discretisedPVariation`, `comparable_diamCoveringNumber_discretisedPVariation`, `lowerBoxDim_circleTree_eq_max_one_lowerVariationIndex`, `upperBoxDim_circleTree_eq_upperVariationIndex`, `doubling_comparable_separatedCardNumber`, `doubling_comparable_diamCoveringNumber` |
| §5, $\Gamma(f)$, anti-Hölder, Prop. 5.1 | `Papers/arxiv_2401_08479/GraphDimension.lean` | `intervalGraph`, `circleGraph`, `euclideanIntervalGraph`, `IsAntiHolderOn`, `upperBoxDim_intervalGraph_le_of_holder`, `le_lowerBoxDim_intervalGraph_of_antiHolder` |
| §5, Prop. 5.2 | `Papers/arxiv_2401_08479/GraphVariationBound.lean` | `intervalVariationIndex`, `upperBoxDim_intervalGraph_le_variationIndex`, `upperBoxDim_circleGraph_le_variationIndex` |
| §5, Thm. 5.3, Cor. 5.4 | `Papers/arxiv_2401_08479/GraphTimeChange.lean` | `upperBoxDim_circleGraph_timeChange_le`, `exists_timeChange_upperBoxDim_circleGraph_eq`, `upperBoxDim_circleTree_eq_iSup_timeChange`, `exists_timeChange_modifiedUpperBoxDim_le_upperBoxDim_circleGraph` |
| §6, Circle lifting & general dyadic zig-zag | `Papers/arxiv_2401_08479/DyadicZigZag.lean` | `liftIccToCircle`, `circleExcursion_liftIccToCircle_eq`, `unitTent`, `multiTent`, `dyadicZigZag`, `isExcursion_dyadicZigZag` |
| §6, Example 6.1 & joint witness | `Papers/arxiv_2401_08479/Examples.lean` | `zigZagBlockPeakCount`, `zigZagReal`, `zigZagCircle`, `upperVariationContent_zigZagCircle`, `circlePVariation_zigZagCircle_eq_top`, `variationIndex_zigZagCircle`, `discretisedPVariationOn_zpow_zigZagReal`, `discretisedPVariationOn_zpow_zigZagReal_of_isNat_rpow`, `witness_zigZagTwo_joint` |
| Doubling witness & boundary values | `Papers/arxiv_2401_08479/TentWitnesses.lean` | `tentReal`, `tentCircle`, `circleTree_tentCircle_iso_Icc`, `witness_tentCircle_doubling`, `variationIndex_tentCircle`, `upperVariationContent_one_tentCircle`, `upperBoxDim_circleTree_tentCircle` |
| Discrepancy counterexamples | `Papers/arxiv_2401_08479/ErrataWitnesses.lean`, `Papers/arxiv_2401_08479/ErrataTreeScale.lean` | `erratum_excursionShift_counterexample`, `erratum_stepCount_not_monotone`, `erratum_quasiSubadditivity_scale_half_false`, `erratum_comparable_missing_four_rpow_false` |

## Reusable Supporting Theory

The general metric-space definition and theory of modified upper box-counting dimension
($\overline{\dim}_{\mathrm{MB}}$, Definition 2.10) from Section 2.2 are formalized in:
- `PaperLib.Topology.MetricSpace.ModifiedBoxDimension`: `Metric.modifiedUpperBoxDim`, countable
  stability, monotonicity, and `Metric.dimH_le_modifiedUpperBoxDim`.

## Formalization Notes

Source formalized: Maik Gröger and Sascha Troscheit,
*On continuum real trees of circle maps and their graphs*, `arXiv:2401.08479v1` (TeX source
`ContinuumTreeDuals.tex`, submitted 2024-01-16).

The compiled results of the paper — Proposition 2.6, Propositions 2.8–2.9, Picard's theorem
(Theorem 3.1), Lemma 3.2, Lemma 4.3, Proposition 4.4, Lemma 4.5, Proposition 4.6, Corollary 4.7,
Propositions 5.1–5.2, Theorem 5.3, Corollary 5.4, and Section 6 Example 6.1 — are formalized under
standard Lean axioms. Five localized discrepancies in formulas, proof steps, or intermediate
displays were identified during formalization; each is documented below with a compiling Lean 4
counterexample on genuine continuous circle maps or excursions and the corresponding repaired
theorem.

---

### 1. Circle-Map Excursion Shift (Section 2, Definition 2.3; `ContinuumTreeDuals.tex`, lines 347–355)

- **Source statement**: Section 2 defines the excursion associated with $f \in C(\mathbb{S}^1)$
  at $a = \arg\min_x f(x)$ as $\widetilde{f}(x) = f(x - a) + b$ with $b = f(a)$ (line 347) and in
  Definition 2.3 (line 353) as $x \mapsto f(x - a) + f(a)$.
- **Discrepancy**: Neither $x \mapsto f(x - a) + f(a)$ nor $x \mapsto f(x - a) - f(a)$ satisfies the
  excursion conditions $\widetilde{f}(0) = \widetilde{f}(1) = 0 \le \widetilde{f}(t)$ on $[0, 1]$ in
  general: shifting by $-a$ evaluates at $-a$ rather than $+a$ when $t = 0$ is fixed at $0$, and
  adding $+f(a)$ fails to normalize the minimum value to $0$ when $f(a) \ne 0$.
- **Compiling counterexample**: `Papers.arxiv_2401_08479.erratum_excursionShift_counterexample`
  in `Papers/arxiv_2401_08479/ErrataWitnesses.lean`. On the non-constant piecewise-linear circle map
  `asymCircleMap` with unique global minimum $f(1/4) = 1$, both
  $t \mapsto f(t - 1/4) + f(1/4)$ and $t \mapsto f(t - 1/4) - f(1/4)$ fail `IsExcursion` (at
  $t = 0$ they equal $8/3 \ne 0$ and $2/3 \ne 0$).
- **Repaired definition**: `circleExcursion f t = f (circleMinPoint f + (t : UnitAddCircle)) - f (circleMinPoint f)`
  in `Papers/arxiv_2401_08479/CircleExcursion.lean`, proved to be an excursion for every
  $f \in C(\mathbb{S}^1)$ (`isExcursion_circleExcursion`).

---

### 2. Non-Monotonicity of Exact Step Count $M_r(f)$ in the Proof of Lemma 4.5 (`ContinuumTreeDuals.tex`, line 996)

- **Source statement**: In the proof of Lemma 4.5 (`ContinuumTreeDuals.tex`, line 996), the paper
  asserts that $M_r^{p_0}(f)$ is non-decreasing as $r \to 0$ (and invokes this monotonicity at
  lines 1003–1011 to bound increments of size in $[2^{-k}, 2^{-(k-1)})$ by $M_{2^{-k}}^{p_0}(f)$).
- **Discrepancy**: The exact-$r$ step count $M_r(g)$ is not monotone in $r$, even for excursion
  functions or $1$-variation $V_r^1$.
- **Compiling counterexample**: `Papers.arxiv_2401_08479.erratum_stepCount_not_monotone` in
  `Papers/arxiv_2401_08479/ErrataWitnesses.lean`. For the piecewise-linear excursion
  `nonMonotoneExcursion` through $(0, 0), (1/6, 1), (2/6, 0), (3/6, 3), (4/6, 2), (5/6, 3), (1, 0)$
  (and its circle lift `nonMonotoneCircle`), one has $M_{4/5} \le 8 < 10 \le M_1$ and
  $V_{4/5}^1 < V_1^1$.
- **Repaired argument**: Lemma 4.5 (`upperVariationIndex_eq_ePVariationIndex` in
  `Papers/arxiv_2401_08479/VariationContent.lean`) holds verbatim; its proof replaces scale
  monotonicity with `exists_exact_half_step_of_disjoint_intervals`, extracting an exact $(r/2)$-step
  partition of cardinality $m$ from any $m$ disjoint intervals of oscillation at least $r$ and
  giving the finite shell bound using $M_{2^{-(k+1)}}(f)$ with prefactor $2^{2p_0}$.

---

### 3. Missing $4^p$ Factor and Counting-Number Distinction in Proposition 4.6, Eq. (4.4) (`ContinuumTreeDuals.tex`, line 1031)

- **Source statement**: Proposition 4.6, Eq. (4.4) (`ContinuumTreeDuals.tex`, lines 1026–1033)
  writes
  $\tfrac{1}{2} V_r^p(f) - \varepsilon \le N_r(\mathcal{T}(f)) \cdot r^p \le V_{r/4}^p(f) + \varepsilon$,
  while its proof (`ContinuumTreeDuals.tex`, lines 1051–1121) works with a strict $r$-separated
  subset ($N_r^{(2)}$).
- **Discrepancy**: On line 1119 of the proof, the paper proves
  $V_{r/4}^p(f) \ge (N_r^{(2)}(\mathcal{T}(f)) - 1)(r/4)^p$, whose rearrangement multiplies the
  right-hand side by $4^p$: $N_r^{(2)}(\mathcal{T}(f)) \cdot r^p \le 4^p V_{r/4}^p(f) + r^p$.
  Omitting $4^p$ renders the stated upper inequality false as $r \to 0^+$. Furthermore, the
  exact-scale lower bound $\tfrac{1}{2} V_r^p(f) - \varepsilon \le N_r(\mathcal{T}(f)) \cdot r^p$
  holds at exact scale $r$ for $N_r^{(2)}$ and $N_r$ (since $N_r^{(2)} \le N_r$), whereas the
  ball-based counts $N_r^{(1)}$ and $N_r^{(3)}$ use radius $r$ (diameter $2r$) and can be strictly
  smaller by a factor of $2$ (asymptotically $\tfrac{1}{4}$ vs. $\tfrac{1}{2}$ on
  $\mathcal{T}(\text{tentCircle}) \cong [0, 1/2]$ at $p = 1$).
- **Compiling counterexample**: `Papers.arxiv_2401_08479.erratum_comparable_missing_four_rpow_false`
  in `Papers/arxiv_2401_08479/ErrataTreeScale.lean`. For the non-constant circle map
  `scaleErratumCircle` ($K_n = 256^n$, $h_n = \frac{5}{4} 16^{-n}$) at $p = 2$ and $r = 16^{-n}$,
  one has $V_{r/4}^2(f) \le 2/3$ while $N_r(\mathcal{T}(f)) r^2 \ge 1$, refuting the unscaled upper
  bound at $\varepsilon = 1/6$ simultaneously for all four counting numbers $N_r, N_r^{(1)},
  N_r^{(2)}, N_r^{(3)}$.
- **Repaired statements**: In `Papers/arxiv_2401_08479/TreeVariationEquiv.lean`,
  `comparable_separatedCardNumber_discretisedPVariation` proves exact-scale
  $\tfrac{1}{2} V_r^p(f) - \varepsilon \le N_r^{(2)}(\mathcal{T}(f)) r^p \le 4^p V_{r/4}^p(f) + \varepsilon$
  (via finite-scale `discretisedPVariation_div_two_le_separatedCardNumber` and
  `separatedCardNumber_mul_rpow_le_four_rpow_discretisedPVariation`), and
  `comparable_diamCoveringNumber_discretisedPVariation` proves exact-scale
  $\tfrac{1}{2} V_r^p(f) - \varepsilon \le N_r(\mathcal{T}(f)) r^p \le 8^p V_{r/8}^p(f) + \varepsilon$
  (using $N_r \le N_{r/2}^{(2)}$). Because $4^p$ is independent of $r$, Proposition 4.6, Eq. (4.5)
  and Corollary 4.7 hold verbatim.

---

### 4. Quasi-Subadditivity Scale $r / 2$ vs. $r / 4$ in the Section 4 Remark (`ContinuumTreeDuals.tex`, lines 1159–1160)

- **Source statement**: The Section 4 remark on quasi-subadditivity (`ContinuumTreeDuals.tex`,
  lines 1156–1167) states that for some fixed $C > 0$,
  $V_r^p(f + g) \le C \bigl(V_{r/2}^p(f) + V_{r/2}^p(g)\bigr)$, and deduces
  $\overline{V}^p(f + g) \le C \bigl(\overline{V}^p(f) + \overline{V}^p(g)\bigr)$ (Eq. (4.6)).
- **Discrepancy**: At finite scale $r / 2$, no universal constant $C > 0$ bounds $V_r^p(f + g)$ in
  terms of $V_{r/2}^p(f) + V_{r/2}^p(g)$ for any $p \ge 1$.
- **Compiling counterexample**: `Papers.arxiv_2401_08479.erratum_quasiSubadditivity_scale_half_excursion_false`,
  `Papers.arxiv_2401_08479.erratum_quasiSubadditivity_scale_half_false`, and
  `Papers.arxiv_2401_08479.erratum_quasiSubadditivity_two_rpow_false` in
  `Papers/arxiv_2401_08479/ErrataWitnesses.lean`. For any $C \in \mathbb{R}$ and $p \ge 1$, taking
  the drifting excursions `driftCircleF N` and `driftCircleG N` yields
  $V_{1/2}^p(f_N), V_{1/2}^p(g_N) \le 2 (1/2)^p$ while $V_1^p(f_N + g_N) \ge 2N$.
- **Repaired statements**: Passing to scale $r / 4$ restores finite-scale quasi-subadditivity with
  constant $4^p$ on both `[0, 1]` and `UnitAddCircle` (`Papers/arxiv_2401_08479/QuasiSubadditivity.lean`):
  $V_r^p(g_1 + g_2) \le 4^p (V_{r/4}^p(g_1) + V_{r/4}^p(g_2))$ (`discretisedPVariationOn_add_le`)
  and $V_r^p(f_1 + f_2) \le 4^p (V_{r/4}^p(f_1) + V_{r/4}^p(f_2))$ (`discretisedPVariation_add_le`),
  and taking $\limsup_{r \to 0^+}$ yields $\overline{V}^p(g_1 + g_2) \le 4^p (\overline{V}^p(g_1) + \overline{V}^p(g_2))$
  (`upperVariationContentOn_add_le`) and
  $\overline{V}^p(f_1 + f_2) \le 4^p (\overline{V}^p(f_1) + \overline{V}^p(f_2))$
  (`upperVariationContent_add_le`), confirming Eq. (4.6).

---

### 5. Example 6.1 Finite-Scale Display and Indexing Slips (`ContinuumTreeDuals.tex`, lines 1552–1570)

- **Source statement**: In Section 6, Example 6.1 (`ContinuumTreeDuals.tex`, lines 1562 and 1570),
  the paper sets $h_n = 2^{-n}$ and $K_n = 2^{pn}$, and evaluates $V_{2^{-k}}^p(f)$ at fixed $k$ on
  line 1570 as $\frac{2^{1+p}}{2^p - 1}$.
- **Discrepancy**: Even treating $K_n = 2^{pn}$ without integer rounding (when $2^p \in \mathbb{N}$,
  e.g. $p = 2$), the geometric sum $2^{1+(1-p)k} \sum_{n=1}^k 2^{(p-1)n}$ evaluates to
  $\frac{2^{1+p}}{2^p - 2} \bigl(1 - 2^{-(p-1)k}\bigr)$, whereas line 1570 omits the factor
  $(1 - 2^{-(p-1)k})$ and writes $2^p - 1$ for $2^p - 2$ (the limiting value
  $\overline{V}^p(f) = \frac{2^{1+p}}{2^p - 2}$ on lines 1563 and 1573 is correct for all $p > 1$).
  With integer peak counts $K_n = \lfloor 2^{pn} \rfloor$ (`zigZagBlockPeakCount`), non-integer
  $2^p$ also exhibits floor rounding at finite scales (for instance, at $p = 3/2, k = 1$,
  $K_1 = \lfloor 2^{3/2} \rfloor = 2$, so $V_{1/2}^{3/2}(g_{3/2}) = \sqrt{2} \ne 2$).
- **Repaired finite-$k$ evaluations & counterexample**: In `Papers/arxiv_2401_08479/Examples.lean`,
  `discretisedPVariationOn_zpow_zigZagReal` proves the exact general finite-$k$ identity
  $V_{2^{-k}}^p(g_p) = \bigl(\sum_{n=1}^k 2 \lfloor 2^{pn} \rfloor 2^{k-n}\bigr) 2^{-pk}$ for all
  $p > 1, k \ge 1$, and `discretisedPVariationOn_zpow_zigZagReal_of_isNat_rpow` (plus
  `discretisedPVariationOn_zpow_zigZagReal_two`) proves
  $V_{2^{-k}}^p(g_p) = \frac{2^{1+p}}{2^p - 2}\bigl(1 - 2^{-(p-1)k}\bigr)$ whenever
  $2^p \in \mathbb{N}$. On the circle lift `zigZagCircle 2` at $p = 2, k = 1$ ($r = 1/2$),
  `discretisedPVariation_half_zigZagCircle_two` yields $V_{1/2}^2(f_2) = 2$, which
  `erratum_example61_fixed_scale_eq_false` distinguishes from both
  $2^{1+2}/(2^2 - 1) = 8/3$ and $2^{1+2}/(2^2 - 2) = 4$.

---

### Minor Typographical Notes

- **Section 6 zig-zag notation (`ContinuumTreeDuals.tex`, lines 1552–1558)**: Prints
  $[2^n, 2^{n-1}]$ for $[2^{-n}, 2^{-(n-1)}]$ and $k$ vs. $j$ in the index of
  $f(2^{-n} + \tfrac{j}{2K_n} 2^{-n})$ (`0 ≤ j ≤ 2 K_n`); `dyadicZigZag` in `DyadicZigZag.lean`
  uses the intended block $[2^{-n}, 2^{-(n-1)}]$.
- **Theorem 5.3 proof notation (`ContinuumTreeDuals.tex`, lines 1426 and 1467–1472)**: Line 1426
  writes $F_k \cap [z_i, z_{i+1}]$ where $\phi(F_k) \cap [z_i, z_{i+1}]$ is meant, and line 1467
  writes $\tfrac18 r_n^p$ while lines 1472–1487 use $\tfrac{1}{8^n} r_n^p$ (justified by
  $\tfrac{1}{2 \cdot 4^n} r_n^p \ge \tfrac{1}{8^n} r_n^p$ for $n \ge 1$); formalized in
  `GraphTimeChange.lean`.
- **Preamble macro (`ContinuumTreeDuals.tex`, line 45)**: Defines `\udim` as `\overline\dim`, while
  lower box dimension in the text uses `\lbd` (`\underline{\dim}_{\mathrm{B}}`).
