# Abelian and Stochastic Sandpile Models on Complete Bipartite Graphs (`arXiv:2409.11811v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every definition, algorithm, proposition, theorem, corollary, remark, and
worked example in `arXiv:2409.11811v1` inside `namespace Papers.arxiv_2409_11811`.

## Source & Attribution

- **Title**: *Abelian and stochastic sandpile models on complete bipartite graphs*
- **Author(s)**: Thomas Selig, Haoyue Zhu
- **Copyright**: Copyright © 2024 Thomas Selig, Haoyue Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.11811 (`arXiv:2409.11811v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Shared Carriers

- **Finite sinked graphs, digraphs & sandpile Markov chains**: `SimpleGraph (Option V)` and
  `completeBipartiteGraph` (`Mathlib`, bridged via `comap_some_completeBipartiteSinkGraph` and
  `completeBipartiteSinkGraphIso`), `Digraph`, `Digraph.IsOrientationOf`, `Digraph.inDegree`, and
  `Digraph.{IsAcyclic,IsSource,IsSink}` (`Mathlib.Combinatorics.Digraph.Basic`,
  `PaperLib.Combinatorics.Digraph.{Basic,Acyclic}`), `TauCeti.Probability.Kernel.PMF`,
  `TauCeti.Probability.MarkovChain.Recurrence` (`Kernel.IsRecurrent`, `Kernel.Reaches`,
  `markovChainLaw`), and `MeasureTheory.Measure.infinitePi` (`Mathlib.Probability.ProductMeasure`),
  via general graph-sandpile theory in
  `PaperLib.Combinatorics.Sandpile.{Abelian,InstructionStack,Stochastic,Orientation}`
  (`SimpleGraph.IsSandpileStable`, `SimpleGraph.detStab`, `SimpleGraph.IsDetRecurrent`,
  `SimpleGraph.IsDharAllowed`, `SimpleGraph.InstructionStack`, `SimpleGraph.stoStab`,
  `SimpleGraph.IsStoRecurrent`, `SimpleGraph.DominatesOrientation`,
  `SimpleGraph.NonSinkOrientation.equivDigraphOrientation`).
- **Stable sorting**: `Tuple.sort` (`Mathlib.Data.Fin.Tuple.Sort`).
- **Young diagrams**: `YoungDiagram` (`Mathlib.Combinatorics.Young.YoungDiagram`), bridged via
  `FerrersDiagram.equivBoundedYoungDiagram`.
- **Connected grid polyominoes**: `Combinatorics.Grid.IsPolyomino` and `Combinatorics.Grid.IsNOmino`
  (`PaperLib.Combinatorics.Grid.Polyomino`), bridged via
  `ParallelogramPolyomino.isPolyomino_cellsZ2` and `ParallelogramPolyomino.isNOmino_cellsZ2`.
- **Motzkin paths**: `Combinatorics.MotzkinStep` and `Combinatorics.MotzkinPath`
  (`PaperLib.Combinatorics.LatticePath.Motzkin`).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2409_11811/Defs.lean` | Sinked complete bipartite graph $K_{m, n}^0$ (`completeBipartiteSinkGraph m n`, `comap_some_completeBipartiteSinkGraph`, `completeBipartiteSinkGraphIso`), bipartite configurations (`BipartiteConfig`, `StableBipartiteConfig`, `stableBipartiteEquiv`, `maxStableBipartiteConfig`), non-decreasing rearrangement `inc`, threshold vector `thresholdCount`, `level`, and Figure 1 deterministic stabilisation trace (`detStab_fig1InitConfig`). |
| `Papers/arxiv_2409_11811/DeterministicRecurrence.lean` | `IsDetRecBipartite`, Markov-chain infinite-visit equivalence (`isDetRecBipartite_iff_ae_infinite_visits`), `DetSortedRec`, threshold characterization of $\mathrm{DetRec}_{m, n}$ (Theorem 4.1, `isDetRecBipartite_iff_forall_thresholdCount_le`), sharp level bounds (`minDetSortedRec`, `level_minDetSortedRec`, `level_maxStableBipartiteConfig`), Algorithm 1 & Proposition 2.4 (`algoK`, `algoK_getElem_eq_thresholdCount`, `algoKSteps_eq`), `countSort`, and linear $O(m + n)$ recurrence test on $\mathrm{Config}_{m, n}$ (Corollary 4.2, `detBurningAlgo`, `detBurningAlgo_eq_true_iff`, `detBurningAlgoSteps_le`). |
| `Papers/arxiv_2409_11811/StochasticRecurrence.lean` | Figure 2 stochastic toppling trace (`stoStab_fig1InitConfig_fig2FinalConfig_pos`), `IsStoRecBipartite`, Markov-chain infinite-visit equivalence (`isStoRecBipartite_iff_ae_infinite_visits`), `StoSortedRec`, forbidden-subconfiguration criterion and non-vacuity witness (`IsForbiddenSubconfig`, `isForbiddenSubconfig_zero_univ`, Theorem 2.1, `isStoRecBipartite_iff_forall_subsets`), prefix-sum characterization (Theorem 2.2, `isStoRecBipartite_iff_forall_prefix_le`), Example 2.3 (`ex23Config_properties`), and Algorithm 2 & Theorem 2.5 (`stoBurningAlgo`, `stoBurningAlgo_eq_true_iff_isStoRecBipartite`, `stoBurningAlgoSteps_le`). |
| `Papers/arxiv_2409_11811/Polyomino.lean` | Lattice paths `NEPath`, parallelogram polyominoes `ParallelogramPolyomino` (`strict_above_iff_le_and_coords_ne`, `strict_above_iff_boundary_and_sep`), Dukes–Le Borgne bijection $\Phi$ (Theorem 4.6, `dukesLeBorgneEquiv`, `level_eq_area_dukesLeBorgneEquiv`), and Example 4.7 / Figure 7 (`fig5_dukesLeBorgne_properties`). |
| `Papers/arxiv_2409_11811/Ferrers.lean` | `FerrersDiagram` (`equivBoundedYoungDiagram`), `FerrersLe`, `Ferrers`, legal $\mathsf{Shift}$/$\mathsf{Add}$ steps and sequences (`FerrersLegalStep`, `FerrersShiftStep.ferrersLegalStep`, `FerrersAddStep.ferrersLegalStep`, `LegalMoveSeq`), compatibility (`IsCompatible`, `isCompatible_iff_exists_shift_and_stronglyCompatible`, `isStoRecBipartite_iff_isCompatible`), Theorem 3.2 (`stoSortedRecFerrersEquiv`), and Example 3.3 & Remarks 3.4–3.5 (`ex33_properties`, `ex33AltMidFerrers`, `ex33MoveSeq_counts`, `topOfFerrers_ferrersOfTop`, `stoRecLabelledFerrersEquiv`, `ex23LabelledFerrers`). |
| `Papers/arxiv_2409_11811/FerrersDAG.lean` | Bipolar `Digraph` $\mathrm{DAG}^{\mathrm{SR}}_{m, n}$ (`DagSRVert`, `DagSREdge`, `dagSR`, `card_dagSRVert_three_three`, `isAcyclic_dagSR`, `dagSR_isSource_iff`, `dagSR_isSink_iff`, `DagSRPath`, `stoSortedRecDagSREquiv`, `level_eq_redEdgeCount_stoSortedRecDagSREquiv`, `ex33_dagSR_properties`), strong compatibility (`IsStronglyCompatible`, `isDetRecBipartite_iff_isStronglyCompatible`), Theorem 4.4 (`detSortedRecFerrersEquiv`), Example 4.5 (`ex45_properties`), and $\mathrm{DAG}^{\mathrm{DR}}_{m, n}$ (`DagDREdge`, `dagDR`, `card_ferrers_three_three`, `isAcyclic_dagDR`, `dagDR_isSource_iff`, `dagDR_isSink_iff`, `DagDRPath`, `detSortedRecDagDREquiv`, `level_eq_redEdgeCount_detSortedRecDagDREquiv`, `ex45_dagDR_properties`). |
| `Papers/arxiv_2409_11811/FerrersPolyomino.lean` | Grid connectivity (`ParallelogramPolyomino.isPolyomino_cellsZ2`, `ParallelogramPolyomino.isNOmino_cellsZ2`), padded Ferrers diagrams (`padFirstFerrers`, `padSecondFerrers`), cell difference (`diffFerrersCells`, `diffFerrersToPolyomino`, `diffFerrersEquiv`), Theorem 4.9 (`dukesLeBorgneEquiv_eq_diffFerrers_comp`), Example 4.8 / Figure 8 (`ex47_diffFerrers_properties`), and shared-carrier row-count proofs (`cells_ne_padSecondFerrers_of_ferrers`, `not_exists_ferrers_four_three_area_eq_padSecond_ex45`). |
| `Papers/arxiv_2409_11811/Motzkin.lean` | Labelled Motzkin paths `LabMotzkinPath` (`motzkin_step_cards_iff`, `card_step_equivalences`, `twiceArea`, `intArea`, `area`), Delest–Viennot bijection $\Xi$ (Theorem 4.11, `delestViennotEquiv`, `area_delestViennotEquiv`), and Example 4.10 / Figure 9 (`exaParaMotz_properties`). |
| `Papers/arxiv_2409_11811/MotzkinAlgorithms.lean` | Direct map $w \mapsto c(w)$ (Definition 4.12, `motzToConfig`), single-pass Algorithm 3 & Theorem 4.14 (`algoMotzToDR`, `algoMotzToDRLists`, `algoMotzToDR_eq_symm`, `exaMotzToDR_properties`), stack-based Algorithm 4 (`algoDRToMotzLoop`, `algoDRToMotzWord`, `algoDRToMotz`), Example 4.15 (`exaDRToMotz_properties`), and Theorem 4.16 (`algoDRToMotz_eq_comp`, `algoDRToMotzEquiv`, `level_eq_area_algoDRToMotz`). |
| `Papers/arxiv_2409_11811.lean` | Top-level umbrella re-exporting all nine modules above. |

## Formalization Notes

1. **Row-count subscript of the second padded Ferrers diagram $F_2'$ (`SSM_CompBip_ArXiv.tex`, Section 4.3, line 739)**:
   In Section 4.3, given a strongly compatible pair $(F_1, F_2) \in \mathrm{Ferrers}_{m, n}^2$,
   $F_2'$ is constructed by adding one cell to each row of $F_2$ and adding a top row of length
   $m + 1$ (`padSecondFerrers`). Line 739 of `SSM_CompBip_ArXiv.tex` writes
   $F_2' \in \mathrm{Ferrers}_{m + 1, n}$; since $F_2$ already has $n$ rows and gains an extra top
   row of length $m + 1$, $F_2'$ has $n + 1$ rows and lies in $\mathrm{Ferrers}_{m + 1, n + 1}$
   (`padSecondFerrers F₂.1 F₂.row_le : Ferrers (m + 1) (n + 1)`), matching Example 4.8 and Figure 8
   where $F_2$ has $3$ rows and $F_2'$ has $4$ rows. On the shared paper carriers `Ferrers`,
   `FerrersDiagram.{cells,area}`, and `padSecondFerrers`, `cells_ne_padSecondFerrers_of_ferrers`
   proves universally that no diagram in `Ferrers (m + 1) n` has the same unit-square cell set as
   `(padSecondFerrers F₂.1 F₂.row_le).1` (for $n \ge 1$), and
   `not_exists_ferrers_four_three_area_eq_padSecond_ex45` proves on Example 4.8 ($m = 3, n = 3$,
   $\mathrm{Area}(F_2') = 14 > 4 \cdot 3$) that no diagram in `Ferrers 4 3` can even match its area.
2. **Indexing, non-degeneracy, and numeric conventions**:
   - **0-indexed finite types**: Top and bottom vertices use `Fin m` and `Fin n` (`0`-indexed) in
     place of the paper's `1`-indexed $[m] = \{1, \dots, m\}$ and $[n] = \{1, \dots, n\}$. Thus
     `thresholdCount ct n j` for `j : Fin n` represents $k_{j + 1} = |\{i \in [m] : c^t_i < j + 1\}|$.
   - **Bipartite size hypotheses**: All results hold for every `m : ℕ` (including the degenerate
     empty-top case `m = 0` where $K_{0, n}^0$ consists of `n` leaves attached to the sink) and
     `[NeZero n]` ($n \ge 1$, matching $1 \le n$ in `SSM_CompBip_ArXiv.tex`), with explicit
     `[NeZero m]` added only where non-empty top parts are required (e.g. non-empty `Ferrers m n`).
   - **Configuration domains of the burning algorithms**: Following Corollary 4.2 (Section 4.1),
     `detBurningAlgo` accepts any raw `BipartiteConfig m n` ($\mathrm{Config}_{m, n}$) and checks
     both stability and deterministic recurrence in $O(m + n)$ steps (`detBurningAlgo_eq_true_iff`),
     whereas following Algorithm 2 (Section 2.2), `stoBurningAlgo` operates on
     `StableBipartiteConfig m n` ($\mathrm{Stable}_{m, n}$).
   - **Level and Motzkin area types**: `level` is formalized over `ℤ` (`level_nonneg_of_isStoRecBipartite`
     proves non-negativity on recurrent configurations), and `LabMotzkinPath.area` is formalized
     over `ℚ` via the trapezoid sum `(w.twiceArea : ℚ) / 2` together with the integer vertex-height
     sum `w.intArea : ℕ` (`area_eq_intArea`).
