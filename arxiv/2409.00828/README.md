# Formalization of *Smarter k-Partitioning of ZX-Diagrams for Improved Quantum Circuit Simulation* (`arXiv:2409.00828`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Matthew Sutcliffe, *"Smarter k-Partitioning of ZX-Diagrams for Improved Quantum Circuit Simulation"* (`arXiv:2409.00828`), proved unconditionally under standard Lean axioms on canonical `Mathlib` and `CslibFrontier` carriers.

## Source & Attribution

- **Title**: *Smarter k-Partitioning of ZX-Diagrams for Improved Quantum Circuit Simulation*
- **Author(s)**: Matthew Sutcliffe
- **Copyright**: Copyright © 2024 Matthew Sutcliffe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.00828 (`arXiv:2409.00828v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, algebraic identities, executable regrouping algorithms, complexity bounds, analytical limits, and structural separation theorems in `main.tex` (Sections 2–4 and Appendices A, B, D, E). Empirical benchmark heatmaps and laptop throughput calibrations (`fig:heatInf`, `fig:timevsigmaCapped`, `fig:heatSig2`, `fig:timevsigmaUncapped`, `fig:timevsigmaB`, and hardware measurements $R_{\mathrm{decomp}}, R_{\mathrm{precomp}}, R_{\mathrm{crossref}}$ in Appendix B/C) are experimental measurements rather than mathematical theorems; the analytical cost and projected-runtime formulas ($S_{\mathrm{decomp}}, S_{\mathrm{precomp}}, S_{\mathrm{crossref}}, T_{\mathrm{decomp}}, T_{\mathrm{smart}}$) and the Gaussian CNOT-spread distribution are formalized directly.

All declarations live inside `namespace Papers.arxiv_2409_00828` and are re-exported by [`Papers/arxiv_2409_00828.lean`](Papers/arxiv_2409_00828/):

- [`ZXCalculus.lean`](Papers/arxiv_2409_00828/ZXCalculus.lean) — Linear-algebraic Z- and X-spiders, Hadamard tensor powers and Euler decomposition, fundamental ZX rewrite rules (phase periodicity, fusion, color change, gate bridges), strong simulation amplitude-probability correspondence, 2-to-2 T-state stabilizer decomposition, exact spider/wire cutting decompositions (`fig:cutting`), generalized bialgebra identity with bipartite vertex-cut lower bound, and the derived 1-cut Hadamard-connectivity toggle rule (Section 2, Appendix E).
- [`SegmentRegrouping.lean`](Papers/arxiv_2409_00828/SegmentRegrouping.lean) — Parameterised ZX-diagram segments built directly on `Cslib.Logic.PL.CSP.FactorTable`, MSB-first bitstring encoding/localization (`decToBin`, `binToDec`, `localiseBits`), exact bridges to `FactorTable.contraction` and `Cslib.Circuits.Frontier.ExplicitTensorNetwork.contraction`, hypergraph-aware surviving parameters $\Delta^*$, executable Algorithm 1 (`regroupPair`), unconditional global contraction soundness, shared-cut invariance, 1-scalar termination, and exact verifications of Table 1, Equation (1), and a 3-way hyperedge witness (Sections 3.2–3.3).
- [`GpuKernel.lean`](Papers/arxiv_2409_00828/GpuKernel.lean) — Exact functional model of the bitwise CUDA kernel `regroup_pair_gpu` (`listing:regroupGPU`), proving bit-for-bit equality between `bitExtract` and `binToDec ∘ localiseBits ∘ decToBin`, complex real/imaginary split-array reconstruction, and entry-for-entry agreement with Algorithm 1 (Appendix A).
- [`CostAnalysis.lean`](Papers/arxiv_2409_00828/CostAnalysis.lean) — Vertex-to-hyperedge dualization on `Hypergraph`, disconnected T-count cost bounds, greedy `minpair` contraction schedule (`cheapestPair`, `minpair`, `greedyRegroupAll`, `sCrossref`, `maxRegroupExponent`) with end-to-end soundness and memory/work bounds, $k = 1$ special-case dominance, crossover balance bound, $O(k \cdot 2^{2n})$ linear-chain complexity, compound-circuit treewidth separation using `CslibFrontier` `SimpleGraph.treewidth`, and exact monotonicity/asymptotics of the Gaussian CNOT-spread distribution (Sections 2.3, 3.3–3.4, 4, Appendices B and D).

## Paper-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2409_00828.*`) | Summary |
| :--- | :--- | :--- |
| §2.1 Z/X-spiders & `hadDef` (`L52–60`) | `zSpider`, `xSpider`, `hadamardTensor`, `hadamard_euler_decomp` | Linear maps on `Fin n → Bool`, `H^{⊗n}` involution, Euler decomposition of `H` |
| §2.1 `fig:zxrules` (`L64–70`) | `zSpider_fusion`, `xSpider_fusion`, `color_change_x_to_z`, `zSpider_phase_periodic` | Fundamental spider fusion, color change, gate bridges (`pauliZ`, `not`, `phaseT`) |
| §2.2 Strong simulation (`L76`) | `strongSimAmplitude_eq_matrix_entry`, `strongSim_measure_eq_norm_sq` | Amplitude `⟨y \| C \| x⟩` and Born rule `P = \|A\|^2` via `Cslib.Quantum.Circuit.measure` |
| §2.2 `2to2decomp` (`L82–86`) | `twoTState_eq_sum_two_stabilizer`, `two_k_tStates_eq_sum_two_pow_k` | Exact 2-to-2 stabilizer decomposition of T-spiders (`2^k` terms for `2k` T-states) |
| §2.3 Disconnected cost (`L93`) | `msbContraction_append_of_disjoint`, `disconnected_sum_ge_balanced`, `disconnected_sum_le_prod` | Product of disconnected scalars; `2 · 2^{αt/2} ≤ 2^{αt_A} + 2^{αt_B} ≤ 2^{αt}` |
| §2.3 `fig:cutting` (`L95–99`) | `zSpider_cutting_decomp`, `xSpider_cutting_decomp`, `wire_cutting_decomp` | Exact 2-term Clifford cutting of arbitrary Z/X-spiders and identity wires |
| §2.3 Hypergraph duality (`L111`) | `vertexEdgeDual`, `dualHyperedge_ncard_eq_degree`, `vertex_cut_to_hyperedge_cut` | Edge-to-vertex, degree-`d` vertex-to-`d`-hyperedge duality |
| §3.2 `eqn:abcdSummandTerms` (`L137–180`) | `abcd_regroup_sound`, `msbContraction_eq_factorTable` | 4-segment 9-cut exact soundness; `144` precomp and `136` cross-ref steps vs `512` |
| §3.3 `table:regroup` (`L183–208`) | `table1_regroup_exact`, `localiseBits_paper_example` | Exact 4-entry table `(AB)_{ac} = A_{a0}B_{0c} + A_{a1}B_{1c}` in `2^3 = 8` steps |
| §3.3 `alg:regroupPseudo` (`L211–250`) | `regroupPair`, `msbEval_regroupPair`, `msbContraction_regroupStep`, `everyParamShared_regroupStep` | Executable Algorithm 1, hypergraph `Δ*`, unconditional contraction invariance |
| §3.3–3.4 `minpair`, `S_precomp`, `S_crossref` (`L261–315`) | `minpair`, `length_distinctPairs`, `greedyRegroupAll_sound`, `greedyStep_head_size_le`, `sCrossref_le_steps_mul_two_pow_max` | `O(k^2)` pair search, greedy `minpair` soundness, peak array size `≤ 2^{minpair}`, cost bound |
| §3.4 / §4 `k = 1` & crossover (`L282, 325, 374, 510`) | `sSmart_k_one_eq_sDecomp`, `optimal_k_le_sDecomp`, `crossover_balance_bound` | Unpartitioned `k = 1` recovers `S_decomp`; optimal `k` never exceeds direct decomposition |
| §4 Linear chain `O(2^{2n})` (`L342`) | `linearChain_total_cuts`, `linearChain_minpair_eq`, `linearChainSeqCost_le_and_example` | `minpair = 2n` for `k ≥ 3`; cost `(k-2)2^{2n} + 2^n ≤ (k-1)2^{2n}` vs `2^{(k-1)n}` |
| §4 CNOT spread (`L346–348`) | `cnotSpreadDensity_div_one`, `cnotSpreadRelative_strictAntiOn`, `cnotSpreadRelative_sigma3_dq4`, `tendsto_cnotSpreadRelative_zero`, `tendsto_cnotSpreadRelative_atTop` | Monotonicity, `e^{-1/2} ∈ (0.60, 0.61)` at `σ = 3, Δq = 4`, `σ → 0⁺` and `σ → ∞` limits |
| App. A `listing:regroupGPU` (`L426–475`) | `bitExtract`, `bitExtract_eq_binToDec_localiseBits`, `regroupPairGpu_eq_regroupPair`, `gpu_paper_bitmasks`, `gpu_paper_index_five` | Exact bitwise and split-complex equivalence between CUDA kernel and Algorithm 1 |
| App. D `app:compoundCircuits` (`L555–573`) | `compoundCliqueGraph`, `compoundCliqueGraph_treewidth_ge`, `compoundCliqueGraph_smart_precomp_le`, `compound_circuit_separation_witness` | Treewidth `≥ m - 1` vs `m`-independent smart-partitioning cost (5-clique witness) |
| App. E Bialgebra & toggle (`L585–601`) | `bialgebra_eq`, `completeBipartite_vertex_cut_ge_min`, `hadamard_clique_toggle_one_cut`, `hadamard_clique_toggle_four_witness` | Generalized `K_{n,m}` bialgebra (`min(n,m)` cuts to `1`) and 1-cut Hadamard-clique toggle |

## Upstream Libraries Reused

- **`CslibFrontier`**:
  - `Cslib.Logic.PL.CSP.FactorTable`, `FactorTable.WellFormed`, `FactorTable.evalAt`, `FactorTable.vars`, `FactorTable.contractionOn`, `FactorTable.contraction`, `FactorTable.contraction_append_of_disjoint`, `FactorTable.toExplicitTensorNetwork`, `FactorTable.contraction_toExplicitTensorNetwork`, `ofDigits_two_eq_lsbValue`, `ofDigits_lt_pow_length`
  - `Cslib.Circuits.Frontier.ExplicitTensorNetwork`, `ExplicitTensorNetwork.contraction`
  - `Cslib.Quantum.Circuit`, `Circuit.run`, `Circuit.measure`, `Circuit.measure_apply`, `Gate.hadamard`, `Gate.not`, `Gate.pauliZ`, `Gate.phaseT`
  - `SimpleGraph.treewidth`, `SimpleGraph.treewidth_top`, `SimpleGraph.treewidth_le_of_hom`
- **`Mathlib`**: `Hypergraph`, `SimpleGraph`, `SimpleGraph.incidenceSet`, `SimpleGraph.ncard_incidenceSet`, `Matrix`, `Complex.exp`, `Real.rpow`, `Real.exp_one_lt_d9`, `Real.exp_one_gt_d9`, `Filter.Tendsto`.

## Formalization Notes

- **Collective parameter count in Section 3.4 (`main.tex:295`, `arXiv:2409.00828`)**: In `main.tex:216` (`alg:regroupPseudo`) and `main.tex:261`, the cost exponent of regrouping two segments $A$ and $B$ is $|P_A \cup P_B|$ (giving $2^6$ for $A(a,b,c)$ and $B(a,b,c,d,e,f)$ in `main.tex:167` and $2^3$ for $A(a,b)$ and $B(b,c)$ in `main.tex:187`). The prose at `main.tex:295` writes $c_A + c_B$, which double-counts shared parameters whenever $P_A \cap P_B \neq \emptyset$. Our formalization uses the exact union cardinality `Papers.arxiv_2409_00828.pairUnionCard`, proves the inclusion-exclusion identity `Papers.arxiv_2409_00828.pairUnionCard_add_inter` ($|P_A \cup P_B| + |P_A \cap P_B| = c_A + c_B$), and records the counterexample witness `Papers.arxiv_2409_00828.pairUnionCard_lt_sum_table1_witness` ($|P_A \cup P_B| = 3 < 4 = c_A + c_B$ on Table 1's connected pair).
- **Hypergraph $\Delta^*$ vs. symmetric difference (`main.tex:278`, `arXiv:2409.00828`)**: The prose at `main.tex:278` describes the surviving cuts after regrouping $A$ and $B$ as their symmetric difference $P_A \Delta P_B$, which holds for 2-uniform graphs but omits shared cuts still incident to a third segment on general hypergraphs. Our formalization implements the exact hypergraph formula $(P_A \Delta P_B) \cup (P_A \cap P_B \cap R)$ of Algorithm 1 (`main.tex:218`) in `Papers.arxiv_2409_00828.exclusiveParams`, proves the 2-uniform specialization `Papers.arxiv_2409_00828.toFinset_exclusiveParams_eq_symmDiff_of_disjoint`, and commits the 3-way hyperedge counterexample witness `Papers.arxiv_2409_00828.three_way_hyperedge_witness` showing $0 \in \Delta^* \setminus (P_A \Delta P_B)$ while verifying exact contraction soundness.
