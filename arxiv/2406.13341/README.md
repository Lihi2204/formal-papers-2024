# Bootstrap Percolation on the High-Dimensional Hamming Graph (`arXiv:2406.13341v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mihyun Kang, Michael Missethan, and Dominik Schmid, *Bootstrap percolation on the high-dimensional Hamming graph* (`arXiv:2406.13341v1`, *SIAM Journal on Discrete Mathematics*, 2025), establishing the critical probability threshold for 2-neighbour bootstrap percolation on the uniform $n$-dimensional Hamming graph $\square_{i=1}^n K_k$ for all $2 \le k \le 2^{\sqrt{n}}$ up to multiplicative constants.

## Source & Attribution

- **Title**: *Bootstrap Percolation on the High-Dimensional Hamming Graph*
- **Author(s)**: Mihyun Kang, Michael Missethan, Dominik Schmid
- **Copyright**: Copyright © 2025 Mihyun Kang, Michael Missethan, Dominik Schmid (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.13341 (`arXiv:2406.13341v1`); DOI: https://doi.org/10.1137/24m1670937; *SIAM Journal on Discrete Mathematics* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All compiled definitions, lemmas, propositions, claims, theorems, corollaries, Figure 1, and the Section 6 open problems and conjecture (`\label{sec:Discussion}`, represented explicitly as `Prop` predicates) in `Hamming_graph_percolation.tex` (`arXiv:2406.13341v1`) are formalized in `namespace Papers.arxiv_2406_13341`. Three minor compiled statement discrepancies are resolved via verified repairs accompanied by explicit Lean counterexample theorems in [Formalization Notes](#formalization-notes).
- **Canonical Shared Carriers**: Built directly on `SimpleGraph.uniformHammingGraph`, `SimpleGraph.piBoxProd`, `SimpleGraph.neighborBootstrapStep`, `SimpleGraph.neighborBootstrapSet`, `SimpleGraph.IsNeighborPercolating`, `ProbabilityTheory.bernoulliHomMeasure`, `ProbabilityTheory.disjointOccur` (with the van den Berg–Kesten inequality `bernoulliHomMeasure_real_disjointOccur_le`), and `TauCeti.hammingSphere`.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2406_13341.lean`](Papers/arxiv_2406_13341/) | Public umbrella exporting all 13 formalization modules |
| [`Defs.lean`](Papers/arxiv_2406_13341/Defs.lean) | Box-product equivalence, projections, 2-neighbour closure, Bernoulli model, critical parameters (`tCrit`, `lCrit`, `pLower`, `pUpper`, `Phi`, `cSeq`, `U_count`, `fFunc`, `seqSpanSet`, `seqOverlapSet`) |
| [`Deterministic.lean`](Papers/arxiv_2406_13341/Deterministic.lean) | Basic closure properties, closedness of projections, projection-vertex and projection-projection spanning, sequentially spanning sets (`\label{subsec:determ.bootstrap}`, Appendix A) |
| [`ProcessAndProb.lean`](Papers/arxiv_2406_13341/ProcessAndProb.lean) | Sequential projection-merging process (`lem_bootstrapprozess` + 2 counterexamples), witnessing quadruples (`lem_wittnessingquad`), VBK (`lem_vandenbergkesten`), second moment (`lem_secondmoment`) |
| [`LowerCount.lean`](Papers/arxiv_2406_13341/LowerCount.lean) | Symmetry of internal-spanning probability (`phiProb`), candidate quadruple count (`lem_U_count` + `Q_2` counterexample), `Phi` ratio bound (`lem_ratio_Phi_estimate`) |
| [`LowerSumDom.lean`](Papers/arxiv_2406_13341/LowerSumDom.lean) | Index-by-index domination lemmas over `j`, `i`, and `d` (`lem_sumdom_j`, `lem_sumdom_i_part_a`, `lem_sumdom_i_part_b`, `lem_sumdom_d_part_a`, `lem_sumdom_d_part_b`) |
| [`LowerReformulation.lean`](Papers/arxiv_2406_13341/LowerReformulation.lean) | Union-bound reformulation (`lem_perc_unionbound_reformulation` + `Q_2` counterexample), constant bound `cSeq ≤ 1000` (`lem_upperboundcubeintspanconst_le`), base case `m ≤ 14` (`lem_probintspanupperbound_small`) |
| [`LowerInductive.lean`](Papers/arxiv_2406_13341/LowerInductive.lean) | Inductive quadruple-sum domination (`lem_triplesumdomination`), full internal-spanning bound `phiProb ≤ Phi` for `0 ≤ m ≤ tCrit n` (`lem_probintspanupperbound`), ambient scaling (`fFunc_univ_eq_choose_mul`) |
| [`LowerBound.lean`](Papers/arxiv_2406_13341/LowerBound.lean) | Large-`ℓ` bound (`claim_expec_to_zero_largeterms`), sum domination over `ℓ` (`lem_sumdom_l`), `lem_triplesumdomination_part2`, bottleneck bound (`lem_percolation_bottleneck`), and `thm_main_threshold_lower` |
| [`UpperSeqCount.lean`](Papers/arxiv_2406_13341/UpperSeqCount.lean) | Exact enumeration of sequentially spanning sequences (`card_seqSpanSet`), expectations (`expec_seqSpanNum`), vertex-transitive endpoint counts, initial-overlap bounds (`lem_bound_seqoverlaplastindex_{a,b}`) |
| [`UpperOverlap.lean`](Papers/arxiv_2406_13341/UpperOverlap.lean) | Auxiliary growth sequence `D_seq`, overlap damping function `Psi`, and `lem_bound_auxfunc_{a,b}` (+ unrestricted `(a)` counterexample `lem_bound_auxfunc_literal_false`) |
| [`UpperOverlapBound.lean`](Papers/arxiv_2406_13341/UpperOverlapBound.lean) | Recursive extension bounds (`lem_bound_seqoverlap_extensions`), product estimate `prod_D_seq_le` (universal constant `3^44`), and overlap bound `lem_bound_seqoverlap` |
| [`UpperBound.lean`](Papers/arxiv_2406_13341/UpperBound.lean) | Second-moment expectation ratio (`lem_expec_to_inf`), whp existence (`cor_Xl_not_0`, `cor_spanningprojection`), odd-dimension extension (`lem_odd_case_distinction`), and `thm_main_threshold_upper` |
| [`Threshold.lean`](Papers/arxiv_2406_13341/Threshold.lean) | Combined `thm_main_threshold_uniform` and `thm_main_threshold`, `critProb_uniformHammingGraph_bounds`, Section 6 `OpenProblem_*` and `Conjecture_HigherInfectionHammingThreshold` predicates, Figure 1 (`fig_seqspanseq_Q4_extensions`), and `joint_nonvacuity_threshold` |

## Key Formalized Results

- **Main Threshold (`\label{thm:main:threshold}`, `Threshold.lean`)**:
  - `Papers.arxiv_2406_13341.thm_main_threshold` and `Papers.arxiv_2406_13341.thm_main_threshold_uniform`: for `2 ≤ k n ≤ 2 ^ √n` (eventually in `n`), `percolatesProb n (k n) (p n) → 0` when `p n ≤ n ^ (-2) * (k n) ^ (-2 * √n + 1)` (`thm_main_threshold_lower`) and `percolatesProb n (k n) (p n) → 1` when `p n ≥ 200 * n ^ (-2) * (k n) ^ (-2 * √n + 1)` (`thm_main_threshold_upper`).
  - `Papers.arxiv_2406_13341.critProb_uniformHammingGraph_bounds`: for sufficiently large `n` and all `2 ≤ k ≤ 2 ^ √n`, `pLower n k ≤ critProb (uniformHammingGraph n k) 2 ≤ pUpper n k`.
- **Verification of Figure 1 and Non-Vacuity (`Threshold.lean`)**:
  - `Papers.arxiv_2406_13341.fig_seqspanseq_Q4_extensions`: verifies the `Q_4` example in `\label{fig:seqspanseq}`, its 2-dimensional projection closure, and all 4 one-step extensions (`seqSpanConst 4 2 2 = 4`).
  - `Papers.arxiv_2406_13341.joint_nonvacuity_threshold`: exhibits `n ≥ 4000000` and `k = 2` where `0 < pLower n k ≤ pUpper n k < 1` and `percolatesProb n k pL < 1 / 2 < percolatesProb n k pU`.
- **Concluding Discussion (`\label{sec:Discussion}`, `Threshold.lean`)**:
  - `OpenProblem_SharpThresholdHamming`, `OpenProblem_GeneralProductGraphThreshold`, `OpenProblem_ThreeNeighborHamming`, and `Conjecture_HigherInfectionHammingThreshold` (all defined as pure `Prop` predicates with `_iff` equivalences).

## Formalization Notes

- **Explicit universal constant in `prod_D_seq_le` / `lem_bound_seqoverlap`**: In the proof of `\label{lem:bound:seqoverlap}` (`Hamming_graph_percolation.tex:1541–1553`), replacing `C_{ℓ*-1} ≤ C_{ℓ*}` (which fails for `k = 2` and even `n`, where `C_{ℓ*} / C_{ℓ*-1} = 2 / 3`) by the universally valid bound `C_{ℓ*-1} ≤ 2 C_{ℓ*}` (`seqSpanConst_le_two_mul_succ`) gives `D_{ℓ*} ≤ 3^7 C_{ℓ*}` and universal constant `3^44` instead of `3^42`, preserving `Θ(1)` in `lem_bound_seqoverlap`.
- **Factor of 2 in `fFunc_d_step_part_a` (`Hamming_graph_percolation.tex:1023`)**: In the proof of `\label{lem:sumdom:d}` (a), `U(ℓ, t_* - 1, ℓ - t_* + 1 - d, d)` decreases by factor `1/2` from `d = 1` to `d = 2` when `k = 2` and `ℓ = t_* + 1`. `fFunc_d_step_part_a` proves `U(d) ≤ 2 U(d + 1)`, which pairs with `(j₁ + 1) / n ≤ 1 / 4` to establish `lem_sumdom_d_part_a` verbatim.
- **Minor hypothesis generalizations and display typos**: `lem_perc_unionbound_reformulation`, `lem_sumdom_j`, `lem_sumdom_i_part_a`, and `lem_sumdom_i_part_b` drop hypotheses redundant from the other binders or unused by the estimates; minor display/index slips inside compiled proofs (`Hamming_graph_percolation.tex` lines 1205, 1295, 1569, 1767, and 1825) are handled cleanly in the formal proofs.

This note records minor statement discrepancies between the literal LaTeX text of Mihyun Kang, Michael Missethan, and Dominik Schmid, *Bootstrap percolation on the high-dimensional Hamming graph* (`Hamming_graph_percolation.tex`, `arXiv:2406.13341v1`), and the repaired statements formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Each entry links compiled source locations to explicit counterexample theorems and repaired formalizations inside `namespace Papers.arxiv_2406_13341`.

### 1. Admissibility Inequality in `I_{G,t}` and `I_{H,t}` (`Hamming_graph_percolation.tex:544,836`)

- **Compiled source**: In Section 3 (`line 544`) and Section 5 (`line 836`), the set of admissible indices `I_{G,t}` / `I_{H,t}` is written with the strict condition `i + d < ℓ`, and used in `\label{lem:perc_unionbound_reformulation}` (`line 553`) and `\label{lem:U()computation}` (`line 845`). However, the preceding explanation (`line 542`) specifically excludes only `i = ℓ - 1` with `d = 2` (since `d ∈ {0, 1, 2}`), which corresponds to `i + d ≤ ℓ`.
- **Counterexamples (`LowerCount.lean`, `LowerReformulation.lean`)**:
  - `Papers.arxiv_2406_13341.lem_U_count_literal_false`: in `Q_2` (`n = 2, k = 2`, `H = Finset.univ`, `t = 2`), the quadruple `(ℓ, i, j, d) = (2, 0, 0, 2)` counts two vertex-at-distance-2 candidate pairs (`U_count 2 2 Finset.univ 2 2 0 0 2 = 2`), whereas `admissibleIndicesLiteral 2 2 2 0 0 2` (requiring `i + d < ℓ`) is false and makes the literal formula in `\label{lem:U()computation}` equal `0`.
  - `Papers.arxiv_2406_13341.lem_perc_unionbound_reformulation_literal_false`: in `Q_2` (`n = 2, k = 2`, `t = 2`) at `p = 1/4`, the literal sum over `admissibleQuadsLiteralFinset 2 2` retains only `(2, 1, 1, 0)` and evaluates to `4 / 256`, strictly less than `percolatesProb 2 2 (1/4) = 31 / 256`.
- **Repair**: `admissibleIndices` replaces `i + d < ℓ` with `i + d ≤ ℓ`, under which `lem_U_count`, `lem_perc_unionbound_reformulation_proj`, `lem_perc_unionbound_reformulation`, and all downstream lower-threshold proofs hold as intended.

### 2. Projection Assumption and Step Replacement Order in `\label{lem:bootstrapprozess}` (`Hamming_graph_percolation.tex:474–482`)

- **Compiled source**: Lemma `\label{lem:bootstrapprozess}` (`line 475`) assumes `H ∈ ℋ_A` without explicitly requiring that `H` be a projection, although the discussion (`lines 471–472`) and item `(4)` (`S_s = {H}`) together with item `(3)` require `H` to be a projection. In addition, item `(2)` (`line 478`) writes `S_{i+1} = S_i ∪ {[H' ∪ H'']} \ {H', H''}` with `H', H'' ∈ S_i` (leaving `H' ≠ H''` implicit and applying set difference after set union, which removes `[H' ∪ H'']` whenever `[H' ∪ H''] ∈ {H', H''}`).
- **Counterexamples (`ProcessAndProb.lean`)**:
  - `Papers.arxiv_2406_13341.lem_bootstrapprozess_literal_false_of_non_projection`: in `Q_3` (`n = 3, k = 2`) with `A = H = {000, 111}`, `H` is internally spanned (`IsInternallySpanned (uniformHammingGraph 3 2) 2 A H`) yet `¬ IsProjection 3 2 H`.
  - `Papers.arxiv_2406_13341.lem_bootstrapprozess_literal_order_false`: in `K_3` (`n = 1, k = 3`) with `H = Finset.univ` (a projection) and `S₁ = {Finset.univ, {2}}`, every distinct pair `H', H'' ∈ S₁` satisfies `[H' ∪ H''] = Finset.univ`, so the literal expression `(S₁ ∪ {[H' ∪ H'']}) \ {H', H''}` equals `∅` rather than `{H}`.
- **Repair**: `lem_bootstrapprozess` includes `IsProjection n k H`, specifies `H' ≠ H''`, and writes `(S i.castSucc \ {H', H''}) ∪ {bpClosure G 2 (H' ∪ H'')}`, matching the intended construction and supporting `lem_wittnessingquad` and all downstream arguments.

### 3. Domain Hypothesis `m ≥ i - 1` in `\label{lem:bound:auxfunc}` (a) (`Hamming_graph_percolation.tex:1434–1437`)

- **Compiled source**: Lemma `\label{lem:bound:auxfunc}` part `(a)` states that for any `(i, s) ∈ ℕ²`, the map `m ↦ Ψ(m, i, s)` is decreasing in its first argument `m` without including the restriction `m ≥ i - 1` stated in part `(b)` (`line 1438`).
- **Counterexample (`UpperOverlap.lean`)**:
  - `Papers.arxiv_2406_13341.lem_bound_auxfunc_literal_false`: for `n = 6, k = 2, i = 3, s = 1`, direct evaluation gives `Psi 6 2 1 3 1 = (15 · 45 · 135)⁻¹ < 135⁻¹ = Psi 6 2 2 3 1`, so `m ↦ Psi 6 2 m 3 1` strictly increases from `m = 1` to `m = 2`.
- **Repair**: `lem_bound_auxfunc_a` assumes `i ≤ m + 1` (i.e., `m ≥ i - 1`), which holds at every invocation in `lem_bound_auxfunc_b`, `lem_bound_seqoverlap_extensions`, and `lem_bound_seqoverlap`. (We also extend `D_seq` recursively via `3 * D_seq (j + 1)` for `j > ℓ*`, where `C_j = 0`, so `Psi` is well-defined on all `ℕ`.)

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2406_13341'
lake exe axioms --module 'Papers.arxiv_2406_13341'
```
