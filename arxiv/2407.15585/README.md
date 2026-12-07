# Formalization of *Competing DEA procedures: analysis, testing, and comparisons*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, algorithms, linear-programming equivalences, and
comparative complexity results of Gregory Koronakos, José H. Dulá, and Dimitris K. Despotis,
*Competing DEA procedures: analysis, testing, and comparisons* (`arXiv:2407.15585v1`, 2024-07-22).

## Formalization Notes

The notes below record two statement discrepancies and two minor notation/typographical
clarifications encountered while formalizing the compiled source text (`main.tex`, lines 1–1263,
`arXiv:2407.15585v1`, 2024-07-22) of Gregory Koronakos, José H. Dulá, and Dimitris K. Despotis,
*Competing DEA procedures: analysis, testing, and comparisons*. Each statement discrepancy is
accompanied by compiling counterexamples on strictly positive DEA datasets satisfying all standing
assumptions of the paper, together with the exact amended statements.

---

### 1. Step 4 Obviation Condition (Section 3.1, Observation 9)

- **Source location**: Section 3.1, Observation 9 (`main.tex`, lines 444–450).
- **Source statement**: Observation 9 states that Step 4 of Procedure `EHD` is obviated when the
  initializing subset $\mathcal{A}^S$ happens to include *all boundary points* of the full
  production possibility set $\mathrm{vrs}(\mathcal{A})$, and that if a single boundary point were
  missing from $\mathcal{A}^S$, only the $\hat{m}$ pre-identified points in
  $\mathcal{B}^S \cup \mathrm{ext}_{\mathcal{B}}^S$ are conclusively classified, necessitating
  Step 4 and Phase 2.
- **Note**: In Procedure `EHD`, Step 3 returns $\mathrm{ext}_{\mathcal{B}}^S = \emptyset$
  (causing Step 4 to return $\mathcal{B} = \mathcal{B}^S$ with
  $\mathrm{vrs}(\mathcal{B}^S) = \mathrm{vrs}(\mathcal{A})$ and matching Phase 2 optimal VRS LP
  scores for all DMUs) **if and only if** $\mathcal{A}^S$ contains every *extreme point* (the
  frame $\mathcal{F} = \mathrm{ext}(\mathrm{vrs}(\mathcal{A}))$), regardless of whether non-extreme
  efficient or weakly efficient boundary points of $\mathrm{vrs}(\mathcal{A})$ lie outside
  $\mathcal{A}^S$. Note that when non-extreme boundary points lie in $\mathcal{A} \setminus \mathcal{A}^S$
  while $\mathcal{F} \subseteq \mathcal{A}^S$, $\mathcal{B}^S$ suffices to score every DMU in
  Step 3 and Phase 2, even though those unexamined boundary points outside $\mathcal{A}^S$ are not
  placed into $\mathcal{B}^S$.
- **Lean counterexample**:
  - `DEA.ehd_benchmark_obviate_step4` (`Papers/arxiv_2407_15585/ProcedureEHD.lean`) and
    `DEA.ehd_benchmark_obviate_step4_boundary_missing` (`Papers/arxiv_2407_15585/Comparison.lean`):
    on the strictly positive 5-DMU dataset `DEA.benchmarkFinsetLex` (`DEA.benchmarkInputs_pos`,
    `DEA.benchmarkOutputs_pos`) with $\mathcal{A}^S = \mathrm{dimSortFrame}(\mathcal{A}) =
    \{a^0, a^1\}$, the boundary points $a^2 = (-3, 3)$ (weakly efficient) and
    $a^3 = (-3/2, 2)$ (non-extreme Pareto-efficient) both belong to
    $\mathrm{frontier}(\mathrm{vrs}(\mathcal{A})) \setminus \mathcal{A}^S$, yet
    $\mathrm{ehdStep3}\;A\;A_S = \emptyset$, $\mathrm{ehdStep4}\;A\;A_S = \mathrm{ehdStep2}\;A_S$,
    and $\mathrm{vrs}(\mathrm{ehdStep2}\;A_S) = \mathrm{vrs}(\mathcal{A})$.
- **Amended statements**:
  - `DEA.ehdStep3_eq_empty_iff` (`Papers/arxiv_2407_15585/ProcedureEHD.lean`): for $A_S \subseteq A$
    and nonempty coordinate type $m$, $\mathrm{ehdStep3}\;A\;A_S = \emptyset$ iff
    $\mathrm{ext}(\mathrm{vrs}(A)) \subseteq A_S$.
  - `DEA.ehdStep3_eq_empty_iff_hull_eq` (`Papers/arxiv_2407_15585/ProcedureEHD.lean`):
    $\mathrm{ehdStep3}\;A\;A_S = \emptyset$ iff
    $\mathrm{vrs}(\mathrm{ehdStep2}\;A_S) = \mathrm{vrs}(A)$.
  - `DEA.ehdStep4_eq_ehdStep2_of_ehdStep3_eq_empty` (`Papers/arxiv_2407_15585/ProcedureEHD.lean`):
    $\mathrm{ehdStep3}\;A\;A_S = \emptyset \implies \mathrm{ehdStep4}\;A\;A_S = \mathrm{ehdStep2}\;A_S$.
  - `DEA.step3_lp_optimal_iff_original_of_ehdStep3_eq_empty`
    (`Papers/arxiv_2407_15585/Comparison.lean`): whenever $\mathrm{ehdStep3}\;A\;A_S = \emptyset$,
    Phase 2 output-VRS LPs over $\mathrm{ehdStep2}\;A_S$ reproduce exact full-dataset $(X, Y)$
    optimal scores.

---

### 2. Step 4 LP Count vs. Partial-Hull Productivity (Section 3.1, Observation 10, Bullet 5)

- **Source location**: Section 3.1, Observation 10, Bullet 5 (`main.tex`, line 461), referencing
  Section 3.1, Table 2 (`main.tex`, lines 329–345).
- **Source statement**: Bullet 5 states that the difference between $n = |\mathcal{A}|$ and the
  number of LPs solved in Step 4 equals the *productivity* of the partial hull
  $\mathrm{vrs}(\mathcal{A}^S)$, defined on line 400 as the number of data points of $\mathcal{A}$
  in $\mathrm{interior}(\mathrm{vrs}(\mathcal{A}^S))$. Table 2 records the number of Step 4 LPs
  as $|\mathcal{B}^S \cup \mathrm{ext}_{\mathcal{B}}^S| - \hat{m}$.
- **Note**: Two separate differences separate $n - (|\mathcal{B}^S \cup \mathrm{ext}_{\mathcal{B}}^S| - \hat{m})$
  from the interior productivity $|\mathcal{A} \cap \mathrm{interior}(\mathrm{vrs}(\mathcal{A}^S))|$:
  1. Because Table 2 counts $|\mathcal{B}^S \cup \mathrm{ext}_{\mathcal{B}}^S| - \hat{m}$ LPs in
     Step 4 (excluding the $\hat{m}$ pre-identified extreme points in $\hat{\mathcal{F}} \subseteq \mathcal{A}^S$),
     $n$ minus the Step 4 LP count exceeds $n$ minus the Step 4 LP size
     $|\mathcal{B}^S \cup \mathrm{ext}_{\mathcal{B}}^S|$ by $\hat{m} \ge 1$ whenever dimension
     sorting is used (`DEA.ehd_card_sub_step4Count_eq`).
  2. Even using the Step 4 LP size $|\mathcal{B}^S \cup \mathrm{ext}_{\mathcal{B}}^S|$, the exact
     complement $\mathcal{A} \setminus (\mathcal{B}^S \cup \mathrm{ext}_{\mathcal{B}}^S)$ is
     $\mathcal{A} \cap (\mathrm{vrs}(\mathcal{A}^S) \setminus \mathcal{B}^S)$
     (`DEA.ehd_card_sub_step4Size_eq`), which equals
     $|\mathcal{A} \cap \mathrm{interior}(\mathrm{vrs}(\mathcal{A}^S))|$ if and only if no point
     of $\mathcal{A} \setminus \mathcal{A}^S$ lies on $\mathrm{frontier}(\mathrm{vrs}(\mathcal{A}^S))$
     (`DEA.ehd_productivity_eq_card_sub_step4Size`).
- **Lean counterexamples**:
  - `DEA.bullet5_dimSortFrame_counterexample` (`Papers/arxiv_2407_15585/Comparison.lean`):
    on the strictly positive 5-DMU dataset `DEA.bullet5FinsetLex` (`DEA.bullet5Inputs_pos`,
    `DEA.bullet5Outputs_pos`, inputs $1,4,5,2,3$ and outputs $1,4,4,3,2$), taking
    $\hat{\mathcal{F}} = \mathrm{dimSortFrame}(\mathcal{A}) = \{b^0, b^1\}$ ($\hat{m} = m = 2$),
    $\mathcal{A}^S = \{b^0, b^1, b^4\}$ ($\hat{\mathcal{F}} \subseteq \mathcal{A}^S \subseteq \mathcal{A}$),
    and $\mathrm{ehdStep3}\;A\;A_S = \{b^3\} \neq \emptyset$, the interior productivity is `1`
    ($\{b^4\}$), while $n - \mathrm{ehdStep4Size} = 2$ (because
    $b^2 \in \mathrm{frontier}(\mathrm{vrs}(\mathcal{A}^S)) \cap (\mathcal{A} \setminus \mathcal{A}^S)$)
    and $n - \mathrm{ehdStep4Count} = 4$.
  - `DEA.ehd_benchmark_witness_134` (`Papers/arxiv_2407_15585/ProcedureEHD.lean`): on
    `DEA.benchmarkFinsetLex` with $A_S = \{a^1, a^3, a^4\}$ and $\hat{\mathcal{F}} = \{a^1\}$
    ($\hat{m} = 1$), interior productivity is `1`, while $n - \mathrm{ehdStep4Size} = 2$ and
    $n - \mathrm{ehdStep4Count} = 3$.
- **Amended statements**:
  - `DEA.ehd_card_sub_step4Size_eq` (`Papers/arxiv_2407_15585/ProcedureEHD.lean`):
    $A.\mathrm{card} - \mathrm{ehdStep4Size}\;A\;A_S =
    |\{x \in A \mid x \in \mathrm{vrs}(A_S) \land x \notin \mathrm{ehdStep2}\;A_S\}|$.
  - `DEA.ehd_productivity_eq_card_sub_step4Size` (`Papers/arxiv_2407_15585/ProcedureEHD.lean`):
    under the sharp boundary-exclusion hypothesis
    $\forall x \in A \setminus A_S,\; x \notin \mathrm{frontier}(\mathrm{vrs}(A_S))$,
    $|\{x \in A \mid x \in \mathrm{interior}(\mathrm{vrs}(A_S))\}| =
    A.\mathrm{card} - \mathrm{ehdStep4Size}\;A\;A_S$.
  - `DEA.ehd_card_sub_step4Count_eq` (`Papers/arxiv_2407_15585/ProcedureEHD.lean`): when
    $\hat{\mathcal{F}} \subseteq A_S \subseteq A$ consists of extreme points of $\mathrm{vrs}(A)$,
    $A.\mathrm{card} - \mathrm{ehdStep4Count}\;A\;A_S\;\hat{\mathcal{F}} =
    |\{x \in A \mid x \in \mathrm{vrs}(A_S) \land x \notin \mathrm{ehdStep2}\;A_S\}| +
    \hat{\mathcal{F}}.\mathrm{card}$.

---

### 3. Minor Source Notation and Typographical Clarifications

- **Section 3.1, Table 1 (Step 3 deleted-domain LP)**: The displayed output-oriented VRS LP in
  Table 1 writes the test unit's input and output vectors with mismatched subscripts ($x_i$ and
  $y_{jo}$). In `Papers/arxiv_2407_15585/OutputVrsLP.lean`, these are unified as the test DMU
  $(x_0, y_0)$ under the explicit DEA standing hypotheses $0 \le y_0$ and $y_0 \ne 0$.
- **Section 3.2, Observation 4 (Procedure `BuildHull` partial hull)**: Observation 4 refers to a
  separating hyperplane between "the partial hull, $\mathrm{vrs}(\bar{\mathcal{A}})$" and the
  test point $b$; as shown in Step 5 of Procedure `BuildHull` and Program `(3)`, the partial hull
  is $\mathrm{vrs}(\bar{\mathcal{F}})$ (with $\bar{\mathcal{A}}$ denoting the unclassified point
  set). `Papers/arxiv_2407_15585/ProcedureBuildHull.lean` formalizes the separating hyperplane with
  respect to $\mathrm{vrs}(\bar{\mathcal{F}})$ under the explicit nonemptiness hypothesis
  $\bar{\mathcal{F}} \ne \emptyset$.

## Source & Attribution

- **Title**: Competing DEA procedures: analysis, testing, and comparisons
- **Authors**: Gregory Koronakos, José H. Dulá, and Dimitris K. Despotis
- **Copyright**: Copyright © 2024 the author(s) (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2407.15585> (`arXiv:2407.15585v1`, Publication Date: 2024-07-22;
  compiled source text in `main.tex`, lines 1–1263; no DOI supplied)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  <https://creativecommons.org/licenses/by/4.0/>
  (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this adaptation are provided without warranties
  of any kind (see Section 5 of `CC BY 4.0` at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2407_15585.lean`,
  `Papers/arxiv_2407_15585/*.lean`, `PaperLib/Geometry/PolyhedralFrame/*.lean`) and companion
  documentation (`README.md`) are an AI-generated adapted work created from the
  source preprint above, translating the mathematical definitions, statements, and proofs into
  Lean 4. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Scope

- **Compiled source coverage**: Covers all mathematical definitions, algorithmic invariants, LP
  duality/feasibility/optimality bridges, Phase 1 complexity identities, Phase 2 score-equivalence
  and size/count tradeoffs, and concrete 5-DMU classification and counterexample witnesses across
  Sections 1–5 of the compiled `.tex` document (`main.tex`, lines 1–1263; ignoring
  `\begin{comment}` blocks, un-included `Tables.tex`, and post-`\end{document}` scratch text at
  lines 1266–1341).
- **Computational & heuristic scope**: Because the compiled preprint also reports Matlab/Gurobi
  timing experiments on the external 48-file `MassiveScaleDEAdata` benchmark suite (Table 4
  hardware specifications, Tables 5–12, and Figures 1–4) and references Khezrimotlagh et al.'s
  external quantile pre-scoring heuristic, those empirical measurements and heuristic scoring rules
  are not asserted as formal theorems. Instead, `DEA.buildHullPrescoreTrace` proves ascending
  pre-score ordering and deterministic iteration complexity for any score function
  `prescore : (m → ℝ) → ℝ`, and all theoretical properties discussed in Sections 4 and 5
  (boundary-to-frame collapse `B = F`, LP-count and LP-size comparisons, and high-density Step 4
  growth) are proved unconditionally.

## Module & Section Mapping

All declarations in `Papers/arxiv_2407_15585/*.lean` reside inside
`namespace Papers.arxiv_2407_15585.DEA` (abbreviated `DEA.*` below):

| Source Section / Topic | Module(s) | Key Formal Declarations |
|:--- |:--- |:--- |
| Polyhedral VRS hulls, frames, slack-separation LP strong duality | `PaperLib.Geometry.PolyhedralFrame.Basic`, `PaperLib.Geometry.PolyhedralFrame.Separation` | `Convex.freeDisposabilityHull`, `Convex.mem_extremePoints_freeDisposabilityHull_iff`, `Set.Finite.freeDisposabilityHull_extremePoints`, `Convex.lexMax_mem_extremePoints_freeDisposabilityHull`, `Convex.exists_isSlackSepPrimalOptimal_and_isSlackSepDualOptimal`, `Convex.exists_hyperplane_translation_extremePoint` |
| Sections 1–2, Eq. `(1)`, Ali's dimension sorting, 5-DMU benchmark | `Papers.arxiv_2407_15585.Model` | `DEA.translatedPoint`, `DEA.dataMatrix`, `DEA.IsParetoEfficientIn`, `DEA.frameFinset`, `DEA.dimSortPoint`, `DEA.dimSortFrame`, `DEA.dimSortFrame_subset_extremePoints`, `DEA.benchmarkFinsetLex`, `DEA.dimSortFrame_benchmark` |
| Section 3.1 Table 1: Output-oriented VRS LP & deleted-domain LP | `Papers.arxiv_2407_15585.OutputVrsLP` | `DEA.IsOutputVrsFeasible`, `DEA.IsOutputVrsOptimal`, `DEA.exists_isOutputVrsOptimal`, `DEA.isOutputVrsOptimal_lt_one_iff`, `DEA.mem_freeDisposabilityHull_sdiff_of_one_lt_isOutputVrsFeasible`, `DEA.isOutputVrsOptimal_eq_one_imp_mem_frontier` |
| Section 3.2 & Section 4.2 Table 3: Procedure `BuildHull`, Program `(3)`, Obs. 1–7 | `Papers.arxiv_2407_15585.ProcedureBuildHull` | `DEA.BuildHullState`, `DEA.IsBuildHullInvariant`, `DEA.IsBuildHullStep`, `DEA.max_barA_eq_max_A`, `DEA.exists_isBuildHullStep`, `DEA.IsBuildHullTrace`, `DEA.isBuildHullTrace_length_eq`, `DEA.isBuildHullTrace_terminates_frame`, `DEA.isBuildHullTrace_translation_count`, `DEA.buildHullPrescoreTrace` |
| Section 3.1 Tables 1–2 & Obs. 1–10: Procedure `EHD` (Steps 2–4) | `Papers.arxiv_2407_15585.ProcedureEHD` | `DEA.ehdFrontier`, `DEA.ehdExterior`, `DEA.ehdStep2`, `DEA.ehdStep3`, `DEA.ehdStep4`, `DEA.ehdStep4_correct`, `DEA.mem_ehdExterior_iff_outputVrsLP`, `DEA.ehdStep3_eq_empty_iff`, `DEA.ehd_card_sub_step4Size_eq`, `DEA.ehd_card_sub_step4Count_eq` |
| Section 2 (`d`), Section 3.3, Section 4.2, Section 5: Density, Phase 2, Comparisons | `Papers.arxiv_2407_15585.Comparison` | `DEA.efficientFinset`, `DEA.density`, `DEA.frameDensity`, `DEA.ehdStep4_eq_frameFinset_of_frontier_subset_extremePoints`, `DEA.phase2_ehdStep4_optimal_iff_original`, `DEA.step3_lp_optimal_iff_original_of_ehdStep3_eq_empty`, `DEA.ehd_steps23_count_eq_buildHull_total`, `DEA.buildHull_dimSort_totalLPCount_reduction`, `DEA.buildHull_lp_size_le_ehdStep4Size`, `DEA.bullet5_dimSortFrame_counterexample` |
| Umbrella re-export | `Papers.arxiv_2407_15585` | Re-exports all five paper modules (`Model`, `OutputVrsLP`, `ProcedureBuildHull`, `ProcedureEHD`, `Comparison`) |

## Build & Verification

Run the scoped build and checks from the repository root:

```bash
lake build PaperLib.Geometry.PolyhedralFrame.Basic PaperLib.Geometry.PolyhedralFrame.Separation Papers.arxiv_2407_15585
lake exe runLinter --no-build PaperLib.Geometry.PolyhedralFrame.Basic PaperLib.Geometry.PolyhedralFrame.Separation Papers.arxiv_2407_15585
lake exe axioms --module Papers.arxiv_2407_15585
```
