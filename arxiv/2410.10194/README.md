# Wire Codes (`arXiv:2410.10194`)

Lean 4 (`v4.36.0`) formalization of **Nouédyn Baspin** and **Dominic J. Williamson**, *"Wire Codes"* (`arXiv:2410.10194`, DOI: `10.22331/q-2026-04-24-2083`).

## Scope & Verification Summary

Every internal definition, algorithm, structural proof, routing construction, weight/degree reduction, graph embedding, Appendix A upper bound, and Section 1.4 concrete code example from `main.tex` is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero `native_decide`, and zero additional axioms:

- **Core wire-code algebra (Sections 2 & 3)**: arbitrary stabilizer code to weight-3, multi-qubit-degree-3 subsystem code (`WireCodeSpec`), bare logical lifting (Lemma 4), logical qubit preservation (Corollary 6), dressed distance lower bound (Lemma 5), and check-relation isomorphism.
- **Weight/degree reduction & general graph embedding (Sections 1.1, 2.5, 2.6)**: `wire_code_weight_reduction` (Theorem 6, $n_{\mathrm{wire}} \le (2\delta+1)n$) and `wire_code_graph_embedding` (Theorem 7, $n_{\mathrm{wire}} \le n + 3\ell_{\max}\delta n$).
- **2D and $D$-dimensional Euclidean wire codes (Sections 2.2 & 2.3)**: self-contained incidence coloring (Lemma 2), full proof of Thompson's $D$-dimensional edge-disjoint grid routing for all $D \ge 3$ (Lemma 1, via odd-even transposition sorting, König regular bipartite edge coloring, and $2(D-1)-1$ coordinate phases), 2D wire codes (Theorem 3), $D \ge 3$ wire codes (Theorem 4), and unified $D \ge 2$ scaling (`wire_code_any_dim`).
- **Parameterized transfers for cited external literature pillars (Sections 1.1, 2.3, 2.4)**: to keep the entire formalization strictly under standard Lean axioms (zero external axioms), the corollaries invoking external published results — good quantum LDPC codes (Panteleev–Kalachev 2022, Leverrier–Zémor 2022, Dinur–Hsieh–Lin–Vidick 2023) and Chuzhoy 2016 Theorem 1.2 (Lemma 3) — are formalized as general-carrier parameter-transfer theorems (`wire_code_bpt_saturation_transfer`, `wire_code_multiblock_bpt_saturation`, `IsCongestionRoutable`, `expander_wire_code_of_routable`, `expander_wire_code_scaling_transfer`), together with unconditional witnesses on complete graphs (`isCongestionRoutable_top`) and concrete codes (`Examples.lean`).
- **Appendix A upper bound**: full unconditional proofs of Baspin–Krishna combinatorial partitioning (Theorem 8, Corollary 7), Bravyi's bare-correctability union lemma and dimension bound, and the subsystem-code expander-subgraph bound (Corollary 8).
- **Section 1.4 concrete examples & joint-hypothesis witnesses**: `[[3, 1, 1]]` repetition code (`rep3Code`), `[[5, 1, 3]]` code (`fiveQubitCode`), and Shor's `[[9, 1, 3]]` code (`shor9Code`), plus unconditional non-degenerate instantiations of every headline theorem.

## Source & Attribution

- **Title**: *Wire Codes*
- **Author(s)**: Nouédyn Baspin, Dominic J. Williamson
- **Copyright**: Copyright © 2024 Nouédyn Baspin, Dominic J. Williamson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.10194 (`arXiv:2410.10194`); DOI: https://doi.org/10.22331/q-2026-04-24-2083
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

- `PaperLib.InformationTheory.Coding.StabilizerCode.Defs`: canonical multi-qubit Pauli group (`InformationTheory.Coding.PauliOp`), symplectic inner product and bilinear form (`PauliOp.symplecticInner`, `PauliOp.symplecticBilin`), Hamming support and weight (`PauliOp.support`, `PauliOp.weight`), stabilizer codes (`InformationTheory.Coding.StabilizerCode`), logical qubits (`StabilizerCode.numLogicalQubits`), and minimum distance (`StabilizerCode.minDist`).
- `Mathlib`: `SimpleGraph`, `SimpleGraph.Walk`, `SimpleGraph.Walk.bypass`, `Equiv.Perm`, `ZMod 2`, `LinearMap.BilinearForm.orthogonal`, `Submodule.finrank`, `Real.log`, and `Real.rpow`.

## Theorem Correspondence

All public declarations live under `namespace Papers.arxiv_2410_10194` and are re-exported by `Papers/arxiv_2410_10194.lean`.

| Paper item (`main.tex` line) | Lean declaration (`Papers.arxiv_2410_10194.*`) | Module | Status |
| --- | --- | --- | --- |
| Definition 1 (`$P$-branch`, L480) | `CheckTree`, `WireCodeSpec`, `WireQubit`, `WireCheck`, `WireCodeSpec.wireCheckOp` | `WireCodeDefs.lean` | Faithful |
| Algorithms 1–3 (L498–580) & Theorem 3 (L582) | `wire_code_2d` | `LatticeWireCodes.lean` | Faithful |
| Lemma 1 (L618, Thompson 1977) | `exists_edgeDisjoint_grid_routing` ($D \ge 3$); `not_exists_edgeDisjoint_grid_routing_dim2_two` (disproof at $D=2, m=2, l=2$); `exists_edgeDisjoint_grid_routing_dim2_half` ($D=2, 2l \le m$) | `Routing.lean`, `RoutingDim2.lean` | Repaired (see Formalization Notes) |
| Lemma 2 (L632) | `exists_matching_partition_incidence` | `Routing.lean` | Faithful |
| Algorithm 4 (L646) & Theorem 4 (L677) | `wire_code_high_dim`, `wire_code_any_dim` | `LatticeWireCodes.lean`, `ScalingCorollaries.lean` | Faithful |
| Corollary 1 (L171) & Corollary 4 (Sec. 2.3, L693) | `wire_code_bpt_saturation_transfer` | `ScalingCorollaries.lean` | Faithful (qLDPC transfer) |
| Corollary 2 (Sec. 1.1 Multi-block, L176) | `wire_code_multiblock_bpt_saturation` | `ScalingCorollaries.lean` | Faithful (qLDPC transfer) |
| Definition 2 (Graph expansion, L712) | `IsEdgeExpander`, `IsInducedExpander` | `UpperBound.lean` | Faithful |
| Lemma 3 (L720, Chuzhoy 2016 Thm. 1.2) | `IsCongestionRoutable`, `isCongestionRoutable_top` | `LatticeWireCodes.lean` | Parameterized transfer |
| Algorithm 5 (L726) & Theorem 5 (L752) | `expander_wire_code_of_routable` | `LatticeWireCodes.lean` | Faithful (routable transfer) |
| Corollary 3 & Corollary 5 (L185, L769) | `expander_wire_code_scaling_transfer` | `ScalingCorollaries.lean` | Faithful (qLDPC + routable transfer) |
| Theorem 1 & Theorem 6 (L135, L814) | `weightReductionSpec`, `wire_code_weight_reduction` | `WeightReduction.lean` | Faithful |
| Theorem 2 & Theorem 7 (Wire code graph embedding, L145, L856) | `WalkWireEmbedding`, `wire_code_graph_embedding` | `WalkEmbedding.lean` | Faithful |
| Lemma 4 (L921) | `WireCodeSpec.bare_logical_structure` | `WireCodeLogical.lean` | Faithful |
| Corollary 6 (L946) | `WireCodeSpec.numLogicalQubits_wireCode` | `WireCodeLogical.lean` | Faithful |
| Lemma 5 (L954) | `WireCodeSpec.minDist_wireCode_bound_max`, `WireCodeSpec.minDist_wireCode_ge`, `WireCodeSpec.minDist_wireCode_ge_sub_one` | `WireCodeDistance.lean` | Faithful |
| Stabilizer check relations (Sec. 3.2) | `WireCodeSpec.checkRelationEquiv` | `WireCodeRelations.lean` | Faithful |
| Theorem 8 (L1071) | `combinatorial_partitioning` | `UpperBound.lean` | Faithful |
| Corollary 7 (L1084) | `amplified_combinatorial_partitioning` | `UpperBound.lean` | Faithful |
| Corollary 8 (L1104) | `subsystem_code_expander_subgraph_bound` | `UpperBound.lean` | Faithful |
| Section 1.4 Examples (L246–300) | `rep3Code`, `rep3Code_params`, `fiveQubitCode`, `fiveQubitCode_params`, `shor9Code`, `shor9Code_params`, and `witness_*` | `Examples.lean` | Faithful |

## Formalization Notes

- **Boundary condition in Lemma 1 (`main.tex`:618–620, `arXiv:2410.10194`)**:
  The informal statement of Lemma 1 asserts edge-disjoint terminal routing in the $D$-dimensional hypercubic grid $[m]^{D-1} \times [c_D m]$ for all $D \ge 2$ and arbitrary injective terminal sets of size $l \le m^{D-1}$ on the two opposite faces $[m]^{D-1} \times \{0\}$ and $[m]^{D-1} \times \{c_D m\}$.
  For $D = 2$, $m = 2$, and $l = 2$, the crossing terminal assignment $(0, 0) \to (1, H)$ and $(1, 0) \to (0, H)$ has **no** pair of edge-disjoint walks in the 2D grid `gridGraph 1 2 H` for any height $H \in \mathbb{N}$: by a $\mathbb{Z}/2$-homology / parity cut argument across the boundary of the $2 \times (H + 1)$ grid (where all interior vertices have degree $3$ and the two left-side corners have degree $2$), any two walks connecting opposite corners must share at least one edge. This counterexample is proved under standard Lean axioms in `Papers.arxiv_2410_10194.not_exists_edgeDisjoint_grid_routing_dim2_two` (`Papers/arxiv_2410_10194/RoutingDim2.lean`).
  - **Sharp repairs**:
    1. For all $D \ge 3$ (the exact regime used by Algorithm 4 and Theorem 4, `main.tex`:677–691), the lemma holds unconditionally for all $m \ge 1$ and $l \le m^{D-1}$ with explicit height constant $c_D = 3(2D - 3)$; proved in `Papers.arxiv_2410_10194.exists_edgeDisjoint_grid_routing` (`Papers/arxiv_2410_10194/Routing.lean`).
    2. For $D = 2$, edge-disjoint routing holds whenever $2l \le m$ (leaving free column tracks for crossing paths); proved in `Papers.arxiv_2410_10194.exists_edgeDisjoint_grid_routing_dim2_half` (`Papers/arxiv_2410_10194/RoutingDim2.lean`).
  - **Impact on downstream results**: None of the paper's main theorems are affected. Theorem 3 ($D = 2$) uses the dedicated planar comb construction of Algorithms 1–3 (`wire_code_2d`, `LatticeWireCodes.lean`) rather than Lemma 1, and Theorem 4 (`wire_code_high_dim`, `LatticeWireCodes.lean`) invokes Lemma 1 strictly for $D \ge 3$.

## Module Layout

| File | Role |
| --- | --- |
| `Papers/arxiv_2410_10194.lean` | Public umbrella re-exporting all 14 modules |
| `Papers/arxiv_2410_10194/SubsystemCode.lean` | Subsystem codes, Bravyi bounds, multi-block replication, graph locality |
| `Papers/arxiv_2410_10194/UpperBound.lean` | Appendix A combinatorial partitioning and expander-subgraph upper bound |
| `Papers/arxiv_2410_10194/WireCodeDefs.lean` | Wire-code check trees, generators, weight-3 and degree-3 proofs |
| `Papers/arxiv_2410_10194/WireCodeLogical.lean` | Bare logical lifting (Lemma 4) and logical-qubit preservation (Corollary 6) |
| `Papers/arxiv_2410_10194/WireCodeDistance.lean` | Dressed distance lower bounds (Lemma 5) |
| `Papers/arxiv_2410_10194/WireCodeRelations.lean` | Stabilizer check-relation linear isomorphism |
| `Papers/arxiv_2410_10194/WeightReduction.lean` | Weight-3, degree-3 reduction (Theorem 6) |
| `Papers/arxiv_2410_10194/WalkEmbedding.lean` | Walk-based graph embedding theorem (Section 2.6, Theorem 7) |
| `Papers/arxiv_2410_10194/GridSort.lean` | Odd-even sorting, regular bipartite edge coloring, coordinate-phase factorization |
| `Papers/arxiv_2410_10194/Routing.lean` | Incidence coloring (Lemma 2) and $D \ge 3$ grid routing (Lemma 1) |
| `Papers/arxiv_2410_10194/RoutingDim2.lean` | $D = 2$ routing counterexample, 2D walk primitives, and $2l \le m$ repair |
| `Papers/arxiv_2410_10194/LatticeWireCodes.lean` | 2D, $D \ge 3$, and congestion-routable graph wire codes |
| `Papers/arxiv_2410_10194/ScalingCorollaries.lean` | Unified $D \ge 2$ scaling, BPT saturation, multi-block, and expander transfer corollaries |
| `Papers/arxiv_2410_10194/Examples.lean` | Section 1.4 concrete codes (`[[3,1,1]]`, `[[5,1,3]]`, `[[9,1,3]]`) and theorem witnesses |
