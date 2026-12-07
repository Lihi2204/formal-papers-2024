# Improving the Fidelity of CNOT Circuits on NISQ Hardware

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dohun Kim, Minyoung Kim, Sarah Meng Li, and Michele Mosca,
*"Improving the Fidelity of CNOT Circuits on NISQ Hardware"* (`arXiv:2405.19891v1`), carried out
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and
zero external axioms.

## Source & Attribution

- **Title**: *Improving the Fidelity of CNOT Circuits on NISQ Hardware*
- **Author(s)**: Dohun Kim, Minyoung Kim, Sarah Meng Li, Michele Mosca
- **Copyright**: Copyright © 2024 Dohun Kim, Minyoung Kim, Sarah Meng Li, Michele Mosca (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.19891 (`arXiv:2405.19891v1`); arXiv quant-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, construction, lemma, proposition, theorem, corollary, walkthrough,
and backend verification in the compiled source of `arXiv:2405.19891v1` (`NAPRC.tex` and its
`\input` fragments through `\end{document}`) is formalized and proved under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`). Empirical matplotlib benchmark plots
(`scripts/5-bchk.tex` and `scripts/8-5-comp_v3.tex`) and package version listings
(`scripts/8-4-hardware.tex`) are non-theorem experimental/environment sections; the underlying cost
functions, goodness-of-fit metrics, topology-generated test circuits, induced-subgraph mappings, and
backend graph parameters are formalized in full. Uncompiled orphan `.tex` files outside `NAPRC.tex`
are excluded.

Four minor compiled source discrepancies (composition order in Definition 2.4, boundary values of
$\alpha(n)$ at $n \le 2$ in Remark 3.2, the disconnected 5-qubit Nairobi subset `{0, 1, 2, 3, 4}` in
Section 5.2 / Table 1, and the `|V_G| = 16` caption typo for 27-qubit Cairo in Figure 16) are
documented with compiling Lean witnesses and sharp repairs under `## Formalization Notes` below.

## Module Map

- [`Papers/arxiv_2405_19891.lean`](Papers/arxiv_2405_19891/) — Umbrella module re-exporting all 11
  formalization modules.
- [`PrelimCNOT.lean`](Papers/arxiv_2405_19891/PrelimCNOT.lean) — Sections 2.1–2.2: single-qubit Pauli operators over
  `ZMod 2`, Clifford group generators and tensor-product structure, single-qubit Clifford
  generation (`cliffordGroup_one_eq_singleQubit`), elementary row/column operations over `ZMod 2`,
  CNOT circuits and parity matrices, full-rank theorem (`isUnit_parityMatrix`), reverse-engineering
  CNOT synthesis (`reverse_engineering_cnot_synthesis`), SWAP circuit synthesis up to qubit
  permutation (`reverse_engineering_cnot_synthesis_up_to_perm`), concrete 4-qubit CNOT/SWAP
  benchmarks, and `erratum_def_cnot_composition`.
- [`HardwareGraphs.lean`](Papers/arxiv_2405_19891/HardwareGraphs.lean) — Section 2.3.1 & Appendix C.1–C.3: edge-weighted
  hardware connectivity graphs (`HardwareGraph`), cut/non-cut vertices and existence of a non-cut
  vertex in any connected graph on at least two vertices (`exists_isNonCutVertex_of_connected`),
  Steiner nodes and Steiner tree solutions built on `SimpleGraph.IsSteinerTree`, the 12-vertex
  `3 × 4` grid example with two minimum Steiner trees of cost `6`, and IBM fake Nairobi (`Fin 7`),
  Guadalupe (`Fin 16`), and Cairo (`Fin 27`) topologies with exact empirical CNOT error rates.
- [`SteinerRouting.lean`](Papers/arxiv_2405_19891/SteinerRouting.lean) — Section 2.3.2 (part 1): initial qubit embeddings
  `QubitMap`, mapped parity matrices, hardware-allowed CNOT/row operations, Hamming-weight pivot
  row/column selection, leaf-pruned Steiner trees (`pruneSteinerTree`), and two-pass Steiner column
  reduction walks (`columnWalkOps_correct`).
- [`PermRowCol.lean`](Papers/arxiv_2405_19891/PermRowCol.lean) — Section 2.3.2 (part 2): unique row-reduction terminal sets
  `rowReductionTerminals`, row reduction walks (`rowWalkOps_cancellation`,
  `rowWalkOps_preserves_col`), partially reduced matrix invariants, minimum-edge active Steiner
  trees (`minEdgeSteinerTreeInActive`), explicit data-level `PermRowCol` reduction steps
  (`PermRowColStep`, `permRowColStep`, `permRowColStep_spec`), and recursive `PermRowCol`
  synthesis (`permRowColLoop`, `permRowCol_correct`, `permRowCol_mapped_correct`).
- [`SteinerRoutingWalkthrough.lean`](Papers/arxiv_2405_19891/SteinerRoutingWalkthrough.lean) — Section 2.3.2 walkthrough:
  complete step-by-step verification of the 4-qubit `PermRowCol` example on the linear 4-qubit
  topology, synthesizing the 9-CNOT routed circuit and 3-SWAP permutation correction.
- [`PauliCliffordChannels.lean`](Papers/arxiv_2405_19891/PauliCliffordChannels.lean) — Section 2.4.1 (part 1): valid Kraus
  quantum channels (`KrausChannel`), $n$-qubit Pauli basis and Pauli group (`pauliGroup`),
  tracelessness of non-scalar Pauli elements (`trace_eq_zero_of_mem_pauliGroup_not_scalar`),
  Clifford conjugation invariance of `pauliGroup`, and single/multi-qubit Pauli and depolarizing
  channels (`PauliChannel`, `IsDepolarizingChannel`, `PauliChannel.cliffordConj`).
- [`AverageGateFidelity.lean`](Papers/arxiv_2405_19891/AverageGateFidelity.lean) — Sections 2.4.1 (part 2), 2.4.2 &
  Appendix A (`T3`): column vectorization and Roth's lemma (`vec_mul_mul_eq_kronecker_mulVec`),
  superoperator representations of channels and unitaries, trace identities for composition and
  tensor products, Uhlmann state fidelity (via `PaperLib.Analysis.Matrix.SchattenNorm`), process
  fidelity, Haar-averaged gate fidelity (via `PaperLib.InformationTheory.UnitaryDesign.SecondMomentExt`),
  and the Horodecki–Nielsen formula (`avgGateFidelity_eq_trace_superoperator`,
  `gateErrorRate_eq_trace_superoperator`).
- [`BenchmarkMetrics.lean`](Papers/arxiv_2405_19891/BenchmarkMetrics.lean) — Sections 3.3 & 5.1–5.2: width factor
  `alphaFactor` and `erratum_rem_range_of_alpha`, benchmark cost functions (`circuitCost`,
  `sumErrorCost`, `failureRateCost`) with strict comparison and monotonicity inequalities,
  $\mathrm{RMSE}$ and max-distance goodness-of-fit metrics, topology-generated non-backtracking
  CNOT circuits, induced-subgraph embeddings (with `not_connected_ibmNairobi_induce_01234` and
  `connected_ibmNairobi_induce_01235`), and unconditional edge-weight/cost/no-crossover theorems for
  Nairobi, Guadalupe, and Cairo.
- [`NoisyCircuitCost.lean`](Papers/arxiv_2405_19891/NoisyCircuitCost.lean) — Section 3 & Appendix A (`T1`, `T2`): error
  probability, average gate fidelity of parallel and consecutive Clifford-conjugated channels
  (`avgGateFidelity_tensor`, `consecutive_clifford_channel_push`), superoperator product trace
  bounds and sharpness witnesses (`trace_one_sub_superoperator_mul_bounds`), approximate average
  gate fidelity of consecutive noisy gates, lifting two-qubit CNOT Pauli noise channels
  (`errorProb_noisyCNOT_tensor_idle`, `avgGateFidelity_two_noisy_cnot_approx`), and the multi-gate
  cost bounds `hardwareCNOTCircuitCost_bounds`.
- [`NoiseAwareTraversal.lean`](Papers/arxiv_2405_19891/NoiseAwareTraversal.lean) — Section 4 (part 1): path fidelity cost
  `rowOpsCost`, cheapest-path Steiner tree traversals for column and row reduction
  (`optColTerminal`, `optRowTerminal`), no-crossover lemmas (`no_crossover_first_traverse_col`,
  `no_crossover_first_traverse_row`), and correctness/cancellation of `naColumnWalkOps` and
  `naRowWalkOps`.
- [`NoiseAwareRouting.lean`](Papers/arxiv_2405_19891/NoiseAwareRouting.lean) — Section 4 (part 2): noise-aware pivot row
  and column selection (`naPivotRows`, `naPivotCols`), minimum-weight active Steiner trees
  (`minWeightSteinerTreeInActive`), explicit data-level `NAPermRowCol` reduction steps
  (`NAPermRowColStep`, `naPermRowColStep`, `naPermRowColStep_spec`), recursive `NAPermRowCol` CNOT
  routing and end-to-end semantic correctness (`naPermRowColLoop`, `naPermRowCol_correct`,
  `naPermRowCol_mapped_correct`), unconditional guarantees on IBM fake Nairobi, Guadalupe, and
  Cairo backends, the 4-cycle noise-aware detour theorem (`cycle4Detour_noise_aware_advantage`),
  and end-to-end weight-sensitivity and separation witnesses (`naPermRowColOps_weight_sensitive`,
  `exists_naPermRowColOps_ne_permRowColOps`).

## Formalization Notes

All items below apply strictly to the compiled source in `arXiv:2405.19891v1`. Each minor
discrepancy has a compiling counterexample and sharp repair in Lean 4 under standard Lean axioms.

### 1. CNOT Circuit Composition Order (Definition 2.4)

- **Location**: `scripts/2-newprelim.tex`, lines 238–250
  (`arXiv:2405.19891v1`, Definition 2.4).
- **Compiled statement**: Given an $n$-qubit CNOT circuit $\mathbf{C}$ with parity matrix
  $\mathbf{A}$, right-concatenating $\mathbf{C}$ with
  $\mathrm{CNOT}(j_0, i_0) \circ \dots \circ \mathrm{CNOT}(j_{t-1}, i_{t-1})$ yields a circuit
  $\mathbf{C}_{\mathrm{syn}}$ whose parity matrix is stated as
  $\mathbf{A}_{\mathrm{syn}} = R(i_{t-1}, j_{t-1}) \cdots R(i_1, j_1) \cdot R(i_0, j_0) \cdot \mathbf{A}$.
- **Clarification and repair**: In the paper's left-to-right circuit-diagram convention (where
  earlier gates precede later gates on the input wires and $\mathrm{CNOT}(c, t)$ updates target
  column/wire $t$ by $x_c \oplus x_t$), right-concatenating $\mathrm{CNOT}(j_k, i_k)$ after
  $\mathbf{C}$ adds output column $j_k$ into output column $i_k$, i.e., right-multiplies
  $\mathbf{A}$ by $C(j_k, i_k) = R(i_k, j_k)$. Left-multiplication by $R(i_0, j_0)$ corresponds
  instead to left-concatenating $\mathrm{CNOT}(j_0, i_0)$ before $\mathbf{C}$ (modifying input wire
  $i_0$).
- **Formal witness and repair**: `Papers.arxiv_2405_19891.erratum_def_cnot_composition`
  (`Papers/arxiv_2405_19891/PrelimCNOT.lean`) witnesses on $n = 2$ with
  $\mathbf{C} = [\mathrm{CNOT}(1, 0)]$ that right-concatenating $\mathrm{CNOT}(0, 1)$ differs from
  $R(1, 0) \cdot \mathrm{parityMatrix}\;2\;\mathbf{C}$, while left-concatenating matches it;
  `Papers.arxiv_2405_19891.parityMatrix_append` establishes the general right-multiplication
  composition law, and `reverse_engineering_cnot_synthesis` synthesizes from row reductions via
  left-concatenation.

### 2. Width Factor Range at $n \le 2$ (Remark 3.2)

- **Location**: `scripts/3-costfunc.tex`, lines 322–333
  (`arXiv:2405.19891v1`, Remark 3.2).
- **Compiled statement**: States that for all $n \in \mathbb{N}$, $1 < \alpha < \frac{5}{4}$, where
  $\alpha(n) = 1 + \frac{2^{n-2}-1}{2^n+1}$.
- **Clarification and repair**: For $n = 2$, $2^{2-2} - 1 = 0$, so $\alpha(2) = 1$ (not strictly
  greater than $1$); over real exponents for $n = 0$ and $n = 1$, $\alpha(0) = \frac{5}{8}$ and
  $\alpha(1) = \frac{5}{6}$. Under the domain condition $n \ge 3$, $1 < \alpha(n) < \frac{5}{4}$
  holds, while $1 \le \alpha(n) < \frac{5}{4}$ holds for all $n \ge 2$ and $0 < \alpha(n) p_i < 1$
  whenever $n \ge 1$ and $0 < p_i < 0.8$.
- **Formal witness and repair**: `Papers.arxiv_2405_19891.erratum_rem_range_of_alpha`
  (`Papers/arxiv_2405_19891/BenchmarkMetrics.lean`) proves
  $\alpha(2) = 1 \wedge \neg(1 < \alpha(2)) \wedge \alpha(1) = 5/6 \wedge \alpha(0) = 5/8$; the
  sharp bounds are `alphaFactor_gt_one` ($3 \le n \implies 1 < \alpha(n)$), `alphaFactor_ge_one`
  ($2 \le n \implies 1 \le \alpha(n)$), `alphaFactor_lt_five_fourths`, and `alphaFactor_mul_lt_one`.

### 3. Five-Qubit Induced Subgraph of IBM Fake Nairobi (Section 5.2 / Table 1)

- **Location**: `scripts/5-bchk.tex`, lines 139–149
  (`arXiv:2405.19891v1`, Section 5.2 / Table 1, referencing Figure 14).
- **Compiled statement**: Selects $V_{G'} = \{0, 1, 2, 3, 4\}$ with $\Phi = [0, 1, 2, 3, 4]$ as an
  example connected 5-vertex subgraph of IBM's fake Nairobi graph (Figure 14, edges
  $(0,1),(1,2),(1,3),(3,5),(4,5),(5,6)$).
- **Clarification and repair**: In `ibmNairobi`, vertex $4$ is adjacent only to vertex $5$, which
  lies outside $\{0, 1, 2, 3, 4\}$, so $G[\{0, 1, 2, 3, 4\}]$ is disconnected. A genuinely connected
  5-vertex induced subgraph is $\{0, 1, 2, 3, 5\}$.
- **Formal witness and repair**: `Papers.arxiv_2405_19891.not_connected_ibmNairobi_induce_01234`,
  `Papers.arxiv_2405_19891.connected_ibmNairobi_induce_01235`, and
  `Papers.arxiv_2405_19891.erratum_nairobi_5qubit_induced_subgraph`
  (`Papers/arxiv_2405_19891/BenchmarkMetrics.lean`), with `naPermRowCol_ibmNairobi_5qubit_correct`
  (`Papers/arxiv_2405_19891/NoiseAwareRouting.lean`) verified on `{0, 1, 2, 3, 5}`.

### 4. Caption Vertex Count for IBM Fake Cairo (Figure 16)

- **Location**: `scripts/8-5-comp_v3.tex`, line 110
  (`arXiv:2405.19891v1`, caption of Figure 16).
- **Compiled statement**: The caption states $\lvert V_G \rvert = 16$ for IBM's fake Cairo backend.
- **Clarification and repair**: As shown by the figure itself (`cairo.tikz`, vertices $0, \dots, 26$),
  the edge-weight table Table 3 (28 couplings spanning vertices up to $26$), and
  the prose in `scripts/5-bchk.tex:4` and `scripts/8-5-comp_v3.tex:426,518` (*"IBM's fake Cairo
  backend hosts 27 qubits"*), the Cairo topology actually has $\lvert V_G \rvert = 27$ vertices (a
  typo carried over from Figure 15, where $\lvert V_G \rvert = 16$).
- **Formal witness**: `Papers.arxiv_2405_19891.erratum_fig_cairo_vertex_count`
  (`Papers/arxiv_2405_19891/HardwareGraphs.lean`) proves `Fintype.card (Fin 27) = 27`,
  `Fintype.card (Fin 27) ≠ 16`, and coupling adjacency `(25, 26)` in `ibmCairo` (defined on
  `Fin 27`, `28` edges), with connectivity and `NAPermRowCol` synthesis proved in
  `ibmCairo_isValid` and `naPermRowCol_ibmCairo_correct`.
