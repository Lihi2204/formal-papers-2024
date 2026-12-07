# Formalization of arXiv:2410.17184: Toward Applying Quantum Computing to Network Verification

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical models, quantum unstructured search
reductions, Brassard–Høyer amplitude amplification analysis, and quantum circuit qubit-count
complexity bounds in *Technical Report: Toward Applying Quantum Computing to Network Verification*
(`arXiv:2410.17184v2`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2410_17184`.

## Source & Attribution

- **Title**: *Technical Report: Toward Applying Quantum Computing to Network Verification*
- **Author(s)**: Kahlil Dozier, Justin Beltran, Kylie Berg, Hugo Matousek, Loqman Salamatian, Ethan Katz-Bassett, Dan Rubenstein
- **Copyright**: Copyright © 2024 Kahlil Dozier, Justin Beltran, Kylie Berg, Hugo Matousek, Loqman Salamatian, Ethan Katz-Bassett, Dan Rubenstein (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.17184v2 (`arXiv:2410.17184v2`, preprint DOI: https://doi.org/10.48550/arXiv.2410.17184); extended technical report based on the HOTNETS '24 workshop paper (DOI: https://doi.org/10.1145/3696348.3696891).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`) for the Lean 4 formalization code (adapted from the CC BY 4.0 source preprint).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, reductions, algorithmic speedups,
complexity formulas, and asymptotic scaling claims in the compiled source `main.tex`
(`arXiv:2410.17184v2`, Sections 2–6):

- **Formalized**:
  - The 4-component Network Verification (NWV) formalism and reduction to `n`-bit unstructured
    search (Sections 2 and 4, `main.tex:178-194, 218-235`).
  - Multi-solution, unique-solution, and unknown-count Grover speedups (`O(√(2^n / k))` and
    `O(2^(n/2))`), classical deterministic/randomized lower bounds (`2^n` and `2^n / 3`), BBBV
    quantum lower bound (`Ω(2^(n/2))`), reversible verifier-to-phase-oracle compilation, and
    concrete `n = 32, 48` numerical runtime comparisons (Section 3, `main.tex:196-216`).
  - Data plane bounded-hop verification with deterministic header modification, static vs.
    header-modifying Pigeonhole reachability bounds, and concrete non-degenerate cycle-exiting and
    100-hop-violating network witnesses (Section 4.1, `main.tex:240-252`).
  - Control plane link-failure waypoint avoidance on `SimpleGraph` with walk-sound routing
    protocols, link-failure cutoffs, biased link-failure quantum product states, full
    Brassard–Høyer amplitude amplification ("Amplified Grover") on `Cslib.Quantum.Qubits`, strict
    query-bound speedup for rare link failures, and a concrete 5-router, 5-edge witness (Section
    4.2, `main.tex:255-268`).
  - Exact Grover analysis for `N = 4` (`k = 1, 2`), monotonicity of the Grover rotation angle in
    `k / N`, and 3-node triangle (`K₃`) link-outage unreachability count (`3` of `8`) (Section 5,
    `main.tex:295-358`).
  - Data plane and control plane qubit-count formulas (with and without mid-circuit reset),
    explicit register-budget accounting, affine header-bit and edge scaling, and exact router
    asymptotics (Section 6, `main.tex:366-409`).
- **Out of scope (empirical / missing assets)**:
  - Section 5's Qiskit `AerSimulator` and IBM Osaka 127-qubit hardware measurement histograms
    (`main.tex:317-358`) are empirical measurements rather than mathematical theorems.
  - The eight figure files referenced via `\includegraphics` in `main.tex` are not included in the
    staged source directory, so gate-level diagrams drawn solely inside those figures are not
    reconstructed.

## Module Structure & Source Correspondence

| Module | Source sections (`main.tex`) | Key declarations (`Papers.arxiv_2410_17184.*`) |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2410_17184/Defs.lean) | §2, §4 (`main.tex:178-268`) | `NWVInstance`, `DataPlaneNetwork`, `RoutingProtocol`, `ControlPlaneNetwork`, `NWVInstance.groverSuccessProb_eq_sin_sq`, `DataPlaneNetwork.exceedsHops_eq_true_iff`, `ControlPlaneNetwork.avoidsWaypoint_eq_true_iff` |
| [GroverSearch.lean](Papers/arxiv_2410_17184/GroverSearch.lean) | §3, §4, §5.1 (`main.tex:196-235, 315-335`) | `NWVInstance.grover_multi_solution_success`, `NWVInstance.grover_unique_solution_success`, `NWVInstance.unknownCount_randomGrover_success`, `NWVInstance.unknownCount_orSearch_spec`, `NWVInstance.eval_phaseOracleCodes_of_verifier`, `classical_unstructured_search_lower_bound`, `quantum_unstructured_search_lower_bound`, `speedup_example_n32`, `speedup_example_n48`, `groverRotationAngle_strictMono_ratio`, `groverRotationAngle_not_antitone`, `grover_four_two_successProb`, `grover_four_one_successProb_one` |
| [AmplifiedGrover.lean](Papers/arxiv_2410_17184/AmplifiedGrover.lean) | §4.2 (`main.tex:156, 267`) | `biasedState`, `norm_biasedState`, `measureProb_biasedState_weightLayer`, `expected_weight_biasedState`, `biased_prob_lt_at_ratio`, `biased_prob_gt_uniform`, `phaseFlip`, `reflectAbout`, `ampAmpIter`, `goodProb_ampAmpIter`, `ampAmp_optimal_success`, `amplifiedGrover_speedup_for_fixed_weight` |
| [NetworkExamples.lean](Papers/arxiv_2410_17184/NetworkExamples.lean) | §4.1, §4.2, §5.2 (`main.tex:240-268, 336-358`) | `DataPlaneNetwork.static_headers_reach_lt_card`, `DataPlaneNetwork.general_reach_lt_card_mul_two_pow`, `DataPlaneNetwork.grover_verification_success`, `ControlPlaneNetwork.grover_verification_success`, `ControlPlaneNetwork.amplifiedGrover_verification_success`, `witnessDataPlane_cycle_exit`, `witnessDataPlane_grover_nonvacuity`, `witnessControlPlane_amplifiedGrover_speedup`, `triangle_unreachable_iff`, `triangle_unreachable_count` |
| [CircuitComplexity.lean](Papers/arxiv_2410_17184/CircuitComplexity.lean) | §6.1, §6.2 (`main.tex:366-409`) | `dataPlaneQubits`, `dataPlaneQubitsReset`, `DataPlaneRegisterBudget`, `dataPlaneQubits_eq_reset_add`, `dataPlaneQubits_headerBits_affine`, `dataPlaneQubits_isTheta_log_headers`, `dataPlaneQubits_not_isBigO_routers`, `dataPlaneQubitsReset_not_isBigO_routers`, `dataPlaneQubits_isTheta_mul_log_routers`, `dataPlaneQubitsReset_isTheta_mul_log_routers`, `controlPlaneQubits`, `controlPlaneQubitsReset`, `controlPlaneQubits_isTheta_edges`, `controlPlaneQubitsReset_isTheta_edges`, `controlPlaneQubits_paperRegime_sub_reset`, `controlPlaneQubitsReset_le_iff`, `controlPlaneQubitsReset_gt_counterexample` |
| [../arxiv_2410_17184.lean](Papers/arxiv_2410_17184/) | Top-level entry point | Re-exports all five modules above. |

## Formalization Notes

1. **Section 6.1 router-count scaling (`main.tex:404`, `arXiv:2410.17184v2`)**: Under the
   parameterization `ℓ = P = R · r`, `k = R`, `G = 5` (with `r ≥ 1`), the text states that the
   required number of qubits scales linearly in `R`. Because `P = R · r` multiplies `⌈log₂ P⌉`,
   both the non-reset formula `dataPlaneQubits n (R * r) (R * r) R 5` and the reset formula
   `dataPlaneQubitsReset n (R * r) (R * r)` grow strictly superlinearly in `R`
   (`Papers.arxiv_2410_17184.dataPlaneQubits_not_isBigO_routers`,
   `Papers.arxiv_2410_17184.dataPlaneQubitsReset_not_isBigO_routers`, and
   `Papers.arxiv_2410_17184.dataPlaneQubitsReset_superlinear_routers`). Their sharp asymptotic
   growth is `Θ(R log R)` (`Papers.arxiv_2410_17184.dataPlaneQubits_isTheta_mul_log_routers`,
   `Papers.arxiv_2410_17184.dataPlaneQubitsReset_isTheta_mul_log_routers`).
2. **Section 5.1 Grover rotation angle and `N = 4, k = 2` probability (`main.tex:315, 334`,
   `arXiv:2410.17184v2`)**:
   - Footnote 1 (`main.tex:334`) describes the Grover rotation angle as "inversely proportional to
     the ratio of solution inputs to the space of all inputs." In standard Grover geometry, the
     rotation angle `2 · arcsin √(k / N)` is strictly *increasing* in `k / N`
     (`Papers.arxiv_2410_17184.groverRotationAngle_strictMono_ratio`, with concrete witness
     `Papers.arxiv_2410_17184.groverRotationAngle_not_antitone` at `N = 4`: `π / 3 < π / 2` as
     `k` increases from `1` to `2`), while the optimal iteration count `≈ (π / 4) √(N / k)` scales
     inversely with `√(k / N)`.
   - For a 2-bit search space (`N = 4`) with two solution headers (`k = 2`, `"00"` and `"10"` in
     `main.tex:315`), the Grover half-angle is `π / 4`, so exact standard Grover yields success
     probability `1 / 2` (`50%`) after every iterate `t`
     (`Papers.arxiv_2410_17184.grover_four_two_successProb`), rather than the `75%` reported
     for the Qiskit simulation on `main.tex:334`. By contrast, for `N = 4, k = 1`, one Grover
     iterate succeeds with probability `1`
     (`Papers.arxiv_2410_17184.grover_four_one_successProb_one`).
3. **Section 3 numerical runtime comparison for `n = 48` (`main.tex:206`, `arXiv:2410.17184v2`)**:
   With `10 ms` per classical evaluation, checking half of `2^48` inputs takes `2^47 / 100`
   seconds, which lies between `44,627` and `44,628` 365-day years
   (`Papers.arxiv_2410_17184.speedup_example_n48`) — roughly a factor of 10 smaller than the
   "just under 450,000 years" printed on `main.tex:206` (which corresponds to `100 ms` per check).
   All remaining figures for `n = 32` (`< 250` days classical, `> 18` hours quantum) and `n = 48`
   (`≈ 194` days quantum) match our proved bounds (`speedup_example_n32`, `speedup_example_n48`).
4. **Section 6.2 control plane mid-circuit reset condition (`main.tex:407`, `arXiv:2410.17184v2`)**:
   Using integer qubit counts (`Nat.clog 2 r` for `⌈log₂ r⌉`), the reset formula `⌈log₂ r⌉ + e + r`
   is at most `⌈log₂ r⌉ + e((r - 1)d) + g` iff `e + r ≤ e((r - 1)d) + g`
   (`Papers.arxiv_2410_17184.controlPlaneQubitsReset_le_iff`). Under the paper's Section 6.2
   regime `d = r - 1`, `g = r` (`r ≥ 2`), this holds identically with savings `e · r · (r - 2)`
   (`Papers.arxiv_2410_17184.controlPlaneQubits_paperRegime_sub_reset`), while without parameter
   bounds the reset expression can exceed the non-reset expression
   (`Papers.arxiv_2410_17184.controlPlaneQubitsReset_gt_counterexample` at
   `r = 2, e = 1, d = 1, g = 1`: `3 < 4`).
5. **Section 4.1 hop-bound boundary convention (`main.tex:242, 250`, `arXiv:2410.17184v2`)**:
   `DataPlaneNetwork.exceedsHops net maxHops` checks `∀ t ≤ maxHops, (rawTrace h t).1 ≠ dst`,
   directly matching "traverse more than `maxHops` hops" (`main.tex:242`); the strict `< 100`
   wording ("prior to the 100th hop", `main.tex:250`) corresponds to instantiating `maxHops = 99`.
