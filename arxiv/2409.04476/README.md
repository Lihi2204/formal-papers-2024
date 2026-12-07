# QUBO Formulation for the Snake-in-the-Box and Coil-in-the-Box Problems (`arXiv:2409.04476v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record six mathematical discrepancies encountered when formalizing Federico Fuidio, Eduardo Canale, and Rafael Sotelo, *"QUBO formulation for the Snake-in-the-box and Coil-in-the-box problems"*, `arXiv:2409.04476v1` (2024-09-05). Each item is witnessed by a compiling formal counterexample in [`Papers/arxiv_2409_04476/Errata.lean`](Papers/arxiv_2409_04476/Errata.lean) under all standing hypotheses stated in the source preprint.

---

### 1. Missing `n ≥ 2` Hypothesis in `theorem_CITB` and `|V₁| = 2^{n+1} - 4`

- **Source location (`arXiv:2409.04476v1`)**: Section III-D (line 354), Section IV-B (`\label{theorem_CITB}`, lines 401–405), and Appendix VI-D (lines 864–867).
- **Statement in source**: The vertex-count identity `|V₁| = 2^{n+1} - 4` and `\label{theorem_CITB}` are stated without restricting the hypercube dimension `n` to `n ≥ 2`.
- **Note**: When `n = 1`, `Q₁` has only `2` vertices and contains no induced cycles of length `L ≥ 3`. Moreover `V_path = {1}` (`2^1 - 1 = 1` vertex) and `V_cycles = ∅`, so `|V₁| = 1` rather than `2^{1+1} - 4 = 0`, `H_C(p) = 1` identically for every `p`, and `(x, p, s) = (0, 0, 0)` minimizes `Q` under valid parameters `(α, β, γ, δ, ε) = (10, 10, 1, 3, 3)` (`0 < γ`, `2^1 γ < δ, ε`, `γ + δ + ε < α, β`) with empty selected vertex set `A_x = ∅` rather than a cycle.
- **Formal counterexample**: `Papers.arxiv_2409_04476.erratum_theorem_citb_dim_one` (`Errata.lean`).
- **Repair in formalization**: `card_citbVertex_cube` (`CoilInTheBox/Gadget.lean`) and `citbCube_minimizer_correct` / `citbCube_minimizer_max_coil` (`CoilInTheBox.lean`) require `2 ≤ n`.

---

### 2. Single-Coordinate Flip Bound `H_R(x̂, p̂, ŝ) ≤ H_R(x, p, s) + 1` in Appendix VI-D

- **Source location (`arXiv:2409.04476v1`)**: Appendix VI-D, Case 2 (lines 884–896, specifically `ε H_R(x̂, p̂, ŝ) ≤ ε H_R(x, p, s) + ε` at line 890) and Case 3 (lines 900–912, specifically line 906).
- **Statement in source**: When altering a single vertex variable from `(x_{v,i}, p_v) = (1, 1)` to `(0, 0)` (in Case 2) or `(x_{u,i}, p_u, s_i) = (1, 1, 1)` to `(0, 0, 0)` (in Case 3), the proof claims `H_R` increases by at most `1`, yielding `ΔQ ≤ ε + δ + γ - α` (respectively `ε + δ + γ - β`).
- **Note**: In `H_R(p) = ∑_{u ∈ V_path} (p_u - ∑_{v : u → v ∈ E⃗₁} p_v)^2`, changing a single coordinate `p_u` affects both the outgoing term at `u` and the incoming term at `u - 1` (each potentially changing by `+3` and `+1`, or both by `+1`). As a result:
  1. Zeroing a single path coordinate `p_5 ← 0` at `N = 7` (`n = 3`) can increase `H_R` by `+4` (from `3` to `7`), and even starting from a valid cycle (`H_C = H_R = 0`), zeroing `p_3 ← 0` increases `H_R` by `+2`.
  2. For an explicit `n = 3` (`N = 7`) binary assignment `(x, p, s)` satisfying `x_{1,i₀} = x_{5,i₀} = 1` under valid parameters `(α, β, γ, δ, ε) = (20, 20, 1, 9, 9)`, the Case 2 modification setting `(x_{5,i₀}, p_5) ← (0, 0)` increases `H_R` from `5` to `9` (`+4`) and strictly *increases* `quboCitbCube` by `+17` (`-20 · 1 + 1 + 9 · 4 = +17`), rather than decreasing it.
- **Formal counterexamples**: `exists_hrCitb_flip_diff_eq_four`, `exists_hrCitb_flip_valid_cycle_diff_eq_two` (`CoilInTheBox/Gadget.lean`), and `erratum_appendix_citb_case2_hr_and_qubo_increase` (`Errata.lean`).
- **Repair in formalization**: `citb_minimizer_isInducedCycle` and `citbCube_minimizer_correct` (`CoilInTheBox.lean`) bypass single-coordinate flip bounds on `H_R` entirely by comparing any global minimizer directly against the indicator assignment of an existing induced cycle of length `4 ≤ L₀ ≤ N + 1`, whose total energy is `-L₀ γ ≤ -4 γ < 0`.

---

### 3. Zero-Energy Evaluation `Q(0, 0, 0) = 0` in Appendix VI-D Case 4

- **Source location (`arXiv:2409.04476v1`)**: Appendix VI-D, Case 4 (lines 914–927, equations `Q(x̂, p̂, ŝ) = 0` at lines 916 and 923).
- **Statement in source**: To rule out `H_C(x, p, s) > 0` and `H_R(x, p, s) > 0`, the proof compares against the all-zeros assignment `(0, 0, 0)` and asserts `Q(0, 0, 0) = 0`.
- **Note**: Because `H_C(0) = (1 - ∑_{u ∈ V_cycle} 0)^2 = 1`, we actually have `Q(0, 0, 0) = δ` (not `0`). Under the theorem's condition `δ > 2^n γ > 0`, `Q(0, 0, 0) = δ ≠ 0`, so comparing `(x, p, s)` against `(0, 0, 0)` adds `+δ` on the left-hand side of `Q(x̂, p̂, ŝ) < Q(x, p, s)` and does not by itself force `H_C = 0` (when `H_C = 1`, `δ` appears on both sides).
- **Formal counterexample**: `erratum_appendix_citb_case4_zero_energy` (`Errata.lean`).
- **Repair in formalization**: As in Item 2, `citb_minimizer_isInducedCycle` and `citbCube_minimizer_correct` compare against a valid cycle indicator of length `4 ≤ L₀ ≤ N + 1`, which achieves negative energy `-L₀ γ < 0`, directly ruling out both `H_C ≥ 1` (which forces `Q ≥ δ - (N + 1)γ > 0`) and `H_R ≥ 1` (which forces `Q ≥ ε - (N + 1)γ > 0`).

---

### 4. Literal Definition of `E_cycles` vs. Figure 1

- **Source location (`arXiv:2409.04476v1`)**: Section III-D, display equation at line 240 (`E_{cycles} = {{i, v} | i ∈ {1, n}, v ∈ V_{cycles}}`), versus Figure 1 (`\label{Fig1}`, lines 250–283) and Section III-D prose (line 356).
- **Statement in source**: Line 240 literally connects every `v = (1, k) ∈ V_cycles` (`3 ≤ k ≤ 2^n - 1`) to `1` and `n` (where `n` is the hypercube dimension) instead of `1` and `k`.
- **Note**: For `n = 3` (`N = 7`), the literal formula gives edges `{1, (1, 4)}` and `{3, (1, 4)}` rather than `{1, (1, 4)}` and `{4, (1, 4)}`, leaving vertex `4` non-adjacent to `(1, 4)` so that `{1, 2, 3, 4, (1, 4)}` does not induce a `5`-cycle.
- **Formal counterexample**: `litCitbEcycGraph` and `erratum_literal_ecyc_breaks_five_cycle` (`Errata.lean`).
- **Repair in formalization**: `citbGadgetGraph` (`CoilInTheBox/Gadget.lean`) uses edges `{1, k}` and `{k, (1, k)}` (`{0, k + 2}` and `{k + 2, cycle k}` in zero-based `Fin N` indexing), matching Figure 1 and Section III-D prose.

---

### 5. Characterization of `H_C = 1` and `n ≥ 2` Omission in SITB

- **Source location (`arXiv:2409.04476v1`)**: Section III-C (line 220) and Appendix VI-C (lines 846 and 848).
- **Statement in source**: Line 220 states that if `H_C = 1`, then `G₁[A_x]` is connected and contains `v₀`; line 846 claims `H_C(x, p, s) ≥ 1` because `Q_n` has no induced path of `2^n` vertices for `n ≥ 2` (though `n ≥ 2` is not stated in `theorem_SITB`), and line 848 asserts that disconnected `G₁[A_x]` implies `H_C(x, p, s) > 1`.
- **Note**: At the all-zeros assignment `(0, 0, 0)` (which satisfies `H_A = H_B = 0`), `H_C(0) = 1` while `A_x = ∅` neither contains `v₀` nor induces a connected graph (`P_N[∅]` is empty). In addition, `Q₀` and `Q₁` do admit `2^n`-vertex induced paths (of `1` and `2` vertices, respectively), so `hcSitb = 1` at minimizers holds only for `n ≥ 2`.
- **Formal counterexample**: `erratum_hcSitb_empty_set_and_zero_vec` (`Errata.lean`).
- **Repair in formalization**: `sitbCube_minimizer_correct` (`SnakeInTheBox.lean`) holds for all `n : ℕ` (including `n = 0, 1`) by proving connectedness directly from the prefix characterization of `hcSitb ≤ 1` when `p ≠ 0`, while the conclusion `hcSitb = 1` is isolated in `hcSitb_eq_one_of_sitbCube_min` with the explicit hypothesis `2 ≤ n`.

---

### 6. General Longest-Induced-Cycle Scope and SITB/CITB Formulation Swap

- **Source location (`arXiv:2409.04476v1`)**: Section III-E (lines 362–364).
- **Statement in source**: Line 364 swaps the SITB and CITB formulations (`"to solve the longest induced path (respectively, longest induced cycle) problem ... we can use the same formulation employed for the CITB (respectively, SITB) problem"`), and Section III-E claims without restriction that substituting an arbitrary graph `G₂ = G` solves the general longest induced cycle problem.
- **Note**: The CITB gadget `citbGadgetGraph N` is triangle-free (`HasInducedCycle 3` never holds for any `N`). If `G` has induced triangles (`C₃`) and no induced cycle of length `4 ≤ L ≤ N + 1` — for example `G = K₃` at `N = 3` and valid parameters `(α, β, γ, δ, ε) = (20, 20, 1, 4, 7)` — then `(0, 0, 0)` minimizes `quboCitb 3 K₃` with `A_x = ∅` rather than returning a `3`-cycle.
- **Formal counterexamples**: `erratum_citbGadgetGraph_triangle_free` and `erratum_citb_triangle_graph_fails` (`Errata.lean`).
- **Repair in formalization**: `sitb_minimizer_longest_induced_path` (`SnakeInTheBox.lean`) handles arbitrary nonempty finite graphs using the SITB formulation, while `citb_minimizer_isInducedCycle` and `citb_minimizer_max_induced_cycle` (`CoilInTheBox.lean`) use the CITB formulation scoped explicitly to induced cycles of length `4 ≤ L ≤ N + 1` under `3 ≤ N` and `∃ L₀, 4 ≤ L₀ ∧ L₀ ≤ N + 1 ∧ G₂.HasInducedCycle L₀`.

## Source & Attribution

- **Title**: *QUBO formulation for the Snake-in-the-box and Coil-in-the-box problems*
- **Author(s)**: Federico Fuidio, Eduardo Canale, Rafael Sotelo
- **Copyright**: Copyright © 2024 Federico Fuidio, Eduardo Canale, Rafael Sotelo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.04476 (`arXiv:2409.04476v1`, 2024-09-05); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All Lean 4 definitions, lemmas, and theorems in `Papers/arxiv_2409_04476/` are verified with zero `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture hypotheses, all inside `namespace Papers.arxiv_2409_04476`.

- **Formalized mathematical scope**:
  - **Section II & III-A (Induced Sub-graph QUBO)**: canonical partial/total induced isomorphism predicates on `SimpleGraph`, QUBO objective `Q = H_A + H_B`, symmetric matrix realization `(inducedQuboMatrix, inducedQuboLinear, inducedQuboConst)` via `Optimization.Qubo.IsQUBOMinSol`, and equivalence between existence of a zero-energy binary minimizer and `Nonempty (G₁ ↪g G₂)`.
  - **Section III-B, IV-A & Appendix VI-A/VI-B (Maximum Common Induced Sub-graph, Theorems 1–2)**: `quboMcis`, matrix realization `mcisQuboMatrix`, global minimizer soundness (`mcis_minimizer_isInducedPartialIso`) and optimality (`mcis_minimizer_max_common_induced_subgraph`, `isQUBOMinSol_mcis_max_common_induced_subgraph`), converse indicator optimality, `P_4` vs `C_4` benchmark (`card = 3`), and parameter-sharpness witnesses at `α = γ` and `β = γ`.
  - **Section III-C, III-E, IV-B & Appendix VI-C (Snake-in-the-Box & Longest Induced Path, Theorem SITB)**: `hcSitb`, prefix-path isomorphism characterization, `sitbQuboMatrix`, `sitb_minimizer_isInducedPath`, `sitb_minimizer_longest_induced_path`, hypercube specialization `sitbCube_minimizer_correct` (`Q_n = SimpleGraph.hypercubeGraph n`), `hcSitb_eq_one_of_sitbCube_min` (for `2 ≤ n`), Section V-A `Q_5` (`13`-edge / `14`-vertex) and `Q_3` (`4`-edge / `5`-vertex) snakes, Table I optimality for `n = 1, 2, 3`, and a joint `n = 3` non-vacuity witness.
  - **Section III-D, III-E, IV-B & Appendix VI-D (Coil-in-the-Box & Longest Induced Cycle, Theorem CITB)**: Figure 1 gadget graph `citbGadgetGraph`, Figure 2 oriented digraph `citbDirectedGadget`, backward-induction zero characterization of `(hcCitb, hrCitb)`, `citbQuboMatrix`, general longest-induced-cycle correctness (`citb_minimizer_isInducedCycle` for lengths `4 ≤ L ≤ N + 1`), hypercube CITB correctness (`citbCube_minimizer_correct`, assuming `2 ≤ n`), Section V-B `Q_5` (`14`-coil) and `Q_2` (`4`-coil) witnesses, optimal `Q_3` `6`-coil, Table I optimality for `n = 1, 2, 3`, and a joint `n = 3` non-vacuity witness.
  - **Discrepancies & repairs**: six mathematical discrepancies identified in `arXiv:2409.04476v1` (omission of `2 ≤ n` in CITB and `|V_1| = 2^(n+1)-4`, Appendix VI-D single-flip bound on `H_R` and zero-energy evaluation `Q(0,0,0) = 0`, literal `{1, n}` definition of `E_cycles`, SITB `H_C = 1` / `n ≥ 2` claims, and general triangle-graph / SITB-CITB swap issues) are formally witnessed by compiling counterexamples in `Errata.lean` and documented in `## Formalization Notes`.
- **Empirical / cited items not formalized as paper theorems**: hardware annealing experiments, shot counts, runtimes, and D-Wave solver comparisons (Section I/V), together with cited historical optimal lengths for dimensions `4 ≤ n ≤ 13` in Table I, lie outside the paper's proved theorems (the concrete `Q_5`, `Q_3`, and `Q_2` snake and coil embeddings found by the solvers are verified).

## Module Map

| File | Mathematical content |
|:--- |:--- |
| `Papers/arxiv_2409_04476.lean` | Root paper export importing all submodules |
| `Papers/arxiv_2409_04476/MaxCommonSubgraph/Defs.lean` | Binary assignments, `phiRel`, `IsInducedPartialIso`, `haInduced`, `haMcis`, `hbTerm`, `hoTerm`, `quboInduced`, `quboMcis` |
| `Papers/arxiv_2409_04476/MaxCommonSubgraph/QuboBridge.lean` | Variable counts and `Optimization.Qubo.quboObj` / `IsQUBOMinSol` matrix bridges for Induced Sub-graph and MCIS |
| `Papers/arxiv_2409_04476/MaxCommonSubgraph/Penalized.lean` | Zero-penalty characterizations and unified penalized-MCIS structural minimizer theorems |
| `Papers/arxiv_2409_04476/MaxCommonSubgraph.lean` | Top-level Induced Sub-graph and MCIS theorems, `P_4` vs `C_4` benchmark, and parameter sharpness witnesses |
| `Papers/arxiv_2409_04476/SnakeInTheBox/Defs.lean` | `hcSitb`, prefix-path isomorphisms, `sitbPenaltyMatrix`, non-existence of `2^n`-snakes for `2 ≤ n` |
| `Papers/arxiv_2409_04476/SnakeInTheBox.lean` | `quboSitb`, `quboSitbCube`, `sitbQuboMatrix`, `theorem_SITB`, Section V-A snakes, Table I (`n = 1, 2, 3`), `n = 3` witness |
| `Papers/arxiv_2409_04476/CoilInTheBox/Gadget.lean` | `CitbVertex`, `citbGadgetGraph`, `citbDirectedGadget`, `citbCycleSet`, `hcCitb`, `hrCitb`, backward induction |
| `Papers/arxiv_2409_04476/CoilInTheBox.lean` | `quboCitb`, `quboCitbCube`, `citbQuboMatrix`, longest-induced-cycle (`4 ≤ L ≤ N + 1`) and `theorem_CITB` (`2 ≤ n`) |
| `Papers/arxiv_2409_04476/CoilInTheBox/Optimality.lean` | `IsQUBOMinSol` CITB corollaries, Section V-B `Q_5`/`Q_2` coils, `Q_3` `6`-coil, Table I (`n = 1, 2, 3`), `n = 3` witness |
| `Papers/arxiv_2409_04476/Errata.lean` | Formal counterexamples on genuine carriers for all six discrepancies in `arXiv:2409.04476v1` |
| `## Formalization Notes` | Detailed mathematical notes and repairs for `arXiv:2409.04476v1` |
