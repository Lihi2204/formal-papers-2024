# Direct Sum Theorems Beyond Query Complexity (`arXiv:2408.15570v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package (`Papers.arxiv_2408_15570`) provides a `0`-`sorry` Lean 4 formalization of the
compiled mathematical content of Daiki Suruga, *Direct sum theorems beyond query complexity*
(`arXiv:2408.15570v1`, DOI: `10.1109/ISIT63088.2025.11195428`), verified solely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

All compiled definitions, intermediate lemmas, propositions, theorems, and corollaries across
Section 1 (`Introduction.tex`), Section 2 (`Preliminaries.tex`), Section 3 (`Technical.tex`),
Section 4 (`Proof_additivity.tex`), Section 5 (`Proof_continuity.tex`), Section 6
(`Proof_algorithms.tex`), Section 7 (`Results.tex`), and Appendices A–B (`Appendix.tex`) are
formalized on genuine measure-theoretic, quantum-channel (CPTP / quantum-comb), and decision-tree
carriers, with two scope disclosures arising from stochastic and quantum oracle behavior near zero
error:

1. **Refuted quantum fixed-error claim in Corollary 3 (`Results.tex:150–159`)**: The classical
   distributional (`C = D`) statement of Corollary 3 (`D([P_D^n, 1/100]) = Θ(n · D̄([P_D, 0]))` and
   `D([P_D^n, 1/100]) = Θ(n · D̄([P_D, 1/(200n)]))` when `μ_min > 1/10`) holds for all stochastic
   classical oracles with `[P_D, 0] ≠ ∅` (`cor_direct_sum_worst_d`, with sharper lower-bound
   constant `9/10` and no `[P_D, 0] ≠ ∅` requirement on Eq. 1 for deterministic oracles in
   `cor_direct_sum_worst_d_deterministic`), and the Markov upper bounds hold universally for both
   `C = D` and `C = QD` (`cor_direct_sum_worst_upper_d`, `cor_direct_sum_worst_upper_qd`). However,
   the quantum distributional (`C = QD`) lower bound at fixed error `1/100` does not hold uniformly
   over quantum CPTP oracles on `|Θ| = 2` with `μ_min = 1/2 > 1/10`, and is refuted under standard
   Lean axioms by `Papers.arxiv_2408_15570.not_cor_direct_sum_worst_zero_qd`.
2. **Deterministic vs. stochastic/quantum zero-error thresholds in Section 5 & Section 7**: For
   deterministic classical oracles (`P.oracle.IsDeterministic`), the uniform `μ_min`-only and
   `|Θ|`-only error thresholds of Lemmas 10 and 12, Proposition 6, Theorem 2, and Theorem 3 hold
   with their exact paper formulas. When stochastic classical or general quantum CPTP oracles are
   allowed, those thresholds depend on the oracle's minimum transition/distinguishability gap; we
   prove both the exact deterministic-oracle threshold theorems, the unconditional right-continuity
   limits `lim_{ε → +0} C̄([P_C, ε]) = C̄([P_C, 0])` and problem-dependent small-`ε` direct-sum
   theorems across all `C ∈ {D, R, QD, QR}`, and machine-checked counterexamples to
   problem-independent `ε` thresholds (`## Formalization Notes`).

## Source & Attribution

- **Title**: *Direct sum theorems beyond query complexity*
- **Author(s)**: Daiki Suruga
- **Copyright**: Copyright © 2025 Daiki Suruga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.15570 (`arXiv:2408.15570v1`); DOI: https://doi.org/10.1109/ISIT63088.2025.11195428; Published (cs.CC, DOI 10.1109/ISIT63088.2025.11195428)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

### Shared Textbook Extraction (`PaperLib/`)

- `PaperLib/Optimization/Minimax/KyFan.lean`: Ky Fan's convexlike–concavelike minimax theorem
  (`PaperLib.Optimization.kyFan_minimax` and `PaperLib.Optimization.exists_isMaxOn_iInf`) on any
  abstract strategy set `S ⊆ α` and nonempty compact subset `U ⊆ β` of a topological space `β`,
  proved via finite-subgame von Neumann minimax and finite-intersection compactness.

### Classical Oracle Complexity (`D` and `R`)

- `Papers/arxiv_2408_15570/ClassicalDefs.lean`: Section 2.1 classical stochastic oracles
  (`ClassicalOracle`), adaptive decision trees (`OracleTree`), and Section 3 technical facts
  (`fact_compactSpace_probabilityMeasure`, `fact_dirac_mem_probabilityMeasures`).
- `Papers/arxiv_2408_15570/ClassicalAlgs.lean`: Borel-randomized classical oracle algorithms
  (`ClassicalAlg`), Fact 3 continuity of expected query cost and standard deviation
  (`fact_continuous_expectedCost`, `fact_continuous_stdDev`), finite mixtures (`mixFin`, `mixTwo`),
  depth truncation (`truncate`), and sequential composition.
- `Papers/arxiv_2408_15570/ClassicalSim.lean`: `n`-fold independent repetition (`repeatN`) and single-
  coordinate simulation (`simulateCoord`) via exact Bayes posterior sampling over simulated coordinates.
- `Papers/arxiv_2408_15570/ClassicalProblems.lean`: classical distributional (`DistProblem`) and
  randomized (`RandProblem`) oracle problems on compact metric Borel parameter spaces `Θ` with
  Euclidean targets `F_θ ⊆ ℝ^d`, plus Appendix B minimax duality (`lem_finite_minimax`,
  `lem_inf_minimax`, `prop_minimax`, `randExp_eq_randExpDual`).
- `Papers/arxiv_2408_15570/ClassicalCore.lean`: Section 4 additivity (`lem_nleq_go`, `lem_leqn_go`,
  `prop_equal_go`, `lem_nE_randomized_go`, `lem_En_randomized_go`, `prop_direct_sum_randomized_go`),
  Section 5 positive-error convexity and continuity (`lem_conti_cd`, `lem_conti_cr`), and Section 6
  asymptotically optimal Chebyshev truncation algorithms (`lem_algo_cd`, `lem_algo_cd_zero`,
  `lem_algo_cr`, `lem_algo_cr_zero`).
- `Papers/arxiv_2408_15570/ClassicalZeroError.lean`: Section 5 zero-error continuity — sharp
  deterministic-oracle bounds (`lem_conti_0_cd_deterministic`,
  `lem_conti_0_cr_deterministic_general`, `lem_conti_0_cr_deterministic`), unconditional
  stochastic right-continuity (`lem_conti_0_cd`, `lem_conti_0_cr`), and finite-support elimination
  (`worst_zero_le_card_support_sub_one`, `one_sub_div_minSupportProb_le_exp`).
- `Papers/arxiv_2408_15570/ClassicalCounterexamples.lean`: stochastic-oracle counterexamples
  `not_lem_conti_0_cd_stochastic` and `not_lem_conti_0_cr_stochastic`, plus the `m`-bit noisy-reveal
  family `noisyRevealDistProblem` / `noisyRevealRandProblem`.

### Quantum Oracle Complexity (`QD` and `QR`)

- `Papers/arxiv_2408_15570/QuantumDefs.lean`: Kraus completely positive maps (`QuantumCPMap`),
  trace-preserving quantum channels (`QuantumChannel`, bridged to upstream
  `Cslib.Quantum.IsTracePreserving` and `Cslib.Quantum.partialTraceRight`), density states
  (`DensityState`), and continuous families of CPTP quantum oracles (`QuantumOracle`).
- `Papers/arxiv_2408_15570/QuantumTrees.lean`, `QuantumSeq.lean`: classically adaptive quantum
  instrument trees (`QuantumTree`), Born-rule step/error probabilities, truncation, tensor-product
  sequential execution (`seqTrees`), and coordinate simulation (`simCoord`).
- `Papers/arxiv_2408_15570/QuantumCombDefs.lean`, `QuantumCombs.lean`: Chiribella–D'Ariano–Peribotti
  stopping-time quantum combs (`StopComb`), Stinespring/isometric dilation back to `QuantumTree`,
  and sequential compactness of bounded-depth classical-output quantum trees
  (`exists_limit_quantumTree`).
- `Papers/arxiv_2408_15570/QuantumAlgs.lean`, `QuantumSim.lean`, `QuantumCore.lean`: Borel-randomized
  quantum algorithms (`QuantumAlg`), `QDistProblem` and `QRandProblem`, quantum minimax duality
  (`qRandExp_eq_qRandExpDual`), Section 4 quantum additivity (`prop_equal_qd`, `prop_equal_qr`),
  Section 5 positive-error continuity (`lem_conti_qd`, `lem_conti_qr`), and Section 6 quantum
  Chebyshev truncation algorithms (`lem_algo_qd`, `lem_algo_qd_zero`, `lem_algo_qr`,
  `lem_algo_qr_zero`).
- `Papers/arxiv_2408_15570/QuantumZeroError.lean`: zero-error quantum right-continuity on finite `Θ`
  for classical-output quantum problems (`lem_conti_0_qd`, `lem_conti_0_qr`) and exact dephased-
  oracle reductions (`exp_ofClassical_zero_eq_qd`, `exp_ofClassical_zero_eq_qr`).
- `Papers/arxiv_2408_15570/QuantumCounterexamples.lean`: counterexamples
  `not_thm_direct_sum_expec_0_d`, `not_thm_direct_sum_expec_0_r`, `not_thm_direct_sum_expec_0_qd`,
  `not_thm_direct_sum_expec_0_qr`, and the unitary-vs-dephasing quantum hybrid lower bound
  `not_cor_direct_sum_worst_zero_qd`.

### Query Complexity Bridges, Separations, and Headline Theorems

- `Papers/arxiv_2408_15570/QueryBridges.lean`: exact 1-to-1 equivalences with upstream `Cslib` and
  `CslibFrontier` (`worst_queryRandProblem_eq_randomizedComplexity`,
  `worst_zero_queryRandProblem_eq_complexity`, `exp_zero_queryRandProblem_eq_zeroErrorComplexity`),
  Appendix A `prop_appendix_cont` (`Appendix.tex:3–5`), and Section 1 Corollary 2
  `cor_direct_sum_one_third` (`Introduction.tex:180–187`).
- `Papers/arxiv_2408_15570/QuerySeparation.lean`: Section 1 Corollary 1 (`Introduction.tex:171–177`)
  both for total Boolean functions via upstream `Cslib.QueryComplexity.andOrTree`
  (`cor_separation_fknn_total`) and for promise Boolean functions achieving the quadratic
  `Θ(√Det(f))` separation (`cor_separation_fknn_promise`), together with the negative resolution of
  Blais and Brody's open question (`not_blais_brody_question`, `Introduction.tex:205`).
- `Papers/arxiv_2408_15570/MainResults.lean`: Section 7 / Section 1 headline results — Theorem 1
  (`thm_unified_amortized_d`, `thm_unified_amortized_r`, `thm_unified_amortized_qd`,
  `thm_unified_amortized_qr`), Proposition 5 (`prop_unified_additivity_d`,
  `prop_unified_additivity_r`, `prop_unified_additivity_qd`, `prop_unified_additivity_qr`),
  Proposition 6 (`prop_direct_sum_expec_d_deterministic`, `prop_direct_sum_expec_r_deterministic`,
  `prop_direct_sum_expec_d`, `prop_direct_sum_expec_r`, `prop_direct_sum_expec_qd`,
  `prop_direct_sum_expec_qr`), Theorem 3 (`thm_direct_sum_expec_0_d_deterministic`,
  `thm_direct_sum_expec_0_r_deterministic`, `thm_direct_sum_expec_0_d`, `thm_direct_sum_expec_0_r`,
  `thm_direct_sum_expec_0_qd`, `thm_direct_sum_expec_0_qr`), Corollary 3 (`cor_direct_sum_worst_d`,
  `cor_direct_sum_worst_d_deterministic`, `cor_direct_sum_worst_upper_d`,
  `cor_direct_sum_worst_upper_qd`), Theorem 2 (`thm_unified_amortized_Theta_d_deterministic`,
  `thm_unified_amortized_Theta_r_deterministic`, `thm_unified_amortized_Theta_d`,
  `thm_unified_amortized_Theta_r`, `thm_unified_amortized_Theta_qd`,
  `thm_unified_amortized_Theta_qr`), and Section 2.3 continuum and discrete parameter-estimation /
  PAC witnesses (`bernoulliEstimation_nondegenerate`, `pacConceptRandProblem_nondegenerate`).

## Formalization Notes

1. **Deterministic vs. stochastic/quantum zero-error thresholds (`Proof_continuity.tex:44–53`,
   `Proof_continuity.tex:116–126`, `Proof_continuity.tex:190–221`, `Results.tex:50–67`,
   `Results.tex:127–144`, `Results.tex:173–182`, `arXiv:2408.15570v1`)**: In the proof of Lemma 10
   (`Lem_conti_0_CD`, `Proof_continuity.tex:66–81`), a deterministic tree `π_r` is partitioned into
   either zero error on all `θ ∈ supp μ` or error `≥ 1` on some `θ₀ ∈ supp μ` (so distributional
   error on a bad seed is at least `μ_min`). That dichotomy holds whenever `P.oracle` is
   deterministic (`lem_conti_0_cd_deterministic`, `lem_conti_0_cr_deterministic_general`, and
   `lem_conti_0_cr_deterministic`, yielding the exact `μ_min^2` and `1 / (128 |Θ|^2)` thresholds
   in `prop_direct_sum_expec_d_deterministic`, `prop_direct_sum_expec_r_deterministic`,
   `thm_direct_sum_expec_0_d_deterministic`, `thm_direct_sum_expec_0_r_deterministic`,
   `thm_unified_amortized_Theta_d_deterministic`, and
   `thm_unified_amortized_Theta_r_deterministic`). Here `lem_conti_0_cr_deterministic_general`
   proves the full `α ≥ 0` (in particular `α ∈ [0, (δ / (4 |Θ|))^3)`) bound
   `(1 - 3δ / (4 - 2δ)) · R̄([P_R, 2α|Θ|/δ]) ≤ R̄([P_R, (δ / (4 |Θ|))^2])` of `Lem_conti_0_CR`,
   while `lem_conti_0_cr_deterministic` provides the `α = 0`, `ε < (δ / (4 |Θ|))^2`
   specialization `(1 - δ) · R̄([P_R, 0]) ≤ R̄([P_R, ε])` (which agrees at `δ = 1 / 2` with
   prefactor `1 / 2`, is tighter for `δ ∈ (1 / 2, 1)`, and has a smaller prefactor than
   `1 - 3δ / (4 - 2δ)` for `δ ∈ (0, 1 / 2)`). When `P.oracle` is stochastic or quantum, a single query can reveal
   `θ ∈ {0, 1}^m` with error `η = 4^{-m} < μ_min^2` while exact zero-error verification requires `m`
   deterministic bit queries. Public standard-Lean-axiom theorems
   `Papers.arxiv_2408_15570.not_lem_conti_0_cd_stochastic`,
   `Papers.arxiv_2408_15570.not_lem_conti_0_cr_stochastic`,
   `Papers.arxiv_2408_15570.not_thm_direct_sum_expec_0_d`,
   `Papers.arxiv_2408_15570.not_thm_direct_sum_expec_0_r`,
   `Papers.arxiv_2408_15570.not_thm_direct_sum_expec_0_qd`, and
   `Papers.arxiv_2408_15570.not_thm_direct_sum_expec_0_qr` witness this phenomenon on genuine
   finite-`Θ` problems satisfying all standing hypotheses. For general stochastic and quantum
   oracles (with classical output `[Subsingleton HOut]` in `QD` and `QR` so finite-dimensional
   quantum-comb compactness applies), we establish unconditional right-continuity
   `lim_{ε → +0} C̄([P_C, ε]) = C̄([P_C, 0])` (`lem_conti_0_cd`, `lem_conti_0_cr`, `lem_conti_0_qd`,
   `lem_conti_0_qr`) and the corresponding small-`ε` direct-sum bounds (`prop_direct_sum_expec_d`,
   `prop_direct_sum_expec_r`, `prop_direct_sum_expec_qd`, `prop_direct_sum_expec_qr`,
   `thm_direct_sum_expec_0_d`, `thm_direct_sum_expec_0_r`, `thm_direct_sum_expec_0_qd`,
   `thm_direct_sum_expec_0_qr`, `thm_unified_amortized_Theta_d`, `thm_unified_amortized_Theta_r`,
   `thm_unified_amortized_Theta_qd`, `thm_unified_amortized_Theta_qr`), matching Theorems 2 and 3 of
   `Introduction.tex:160–169, 193–200`. Specifically:
   - The general stochastic/quantum Proposition 6 statements (`prop_direct_sum_expec_d`,
     `prop_direct_sum_expec_r`, `prop_direct_sum_expec_qd`, `prop_direct_sum_expec_qr`) include the
     zero-error feasibility hypothesis `(P.feasible 0).Nonempty` (implicitly permitted by
     `Technical.tex:4` and required for the `Results.tex:76–98` reduction to `Lem_conti_0_CD` and
     `Lem_conti_0_CR`, which fails without it on `[P_C, 0] = ∅` stochastic problems such as
     `Bern(1/3)` vs `Bern(2/3)`), while the deterministic classical variants
     `prop_direct_sum_expec_d_deterministic` and `prop_direct_sum_expec_r_deterministic` do not
     require `(P.feasible 0).Nonempty`.
   - The Theorem 2 formalizations (`thm_unified_amortized_Theta_*`) state explicit uniform lower
     bounds `(1 / 2) · C̄([P_C, 0]) ≤ C([P_C^n, ε]) / n` (or `1 - √ε` in the deterministic `D`
     case) and `o(1)` asymptotic upper bounds `C([P_C^n, ε]) / n ≤ C̄([P_C, 0]) + err n` with
     `err n → 0`, matching what the `Results.tex:183–186` proof establishes without asserting
     existence of `lim_{n → ∞} C([P_C^n, ε]) / n`.
2. **Quantum (`C = QD`) vs. classical (`C = D`) behavior in Corollary 3 (`Results.tex:150–160`,
   `arXiv:2408.15570v1`)**: Corollary 3 states that for any finite-`Θ` distributional problem `P_C`
   (`C ∈ {D, QD}`) with non-trivial distribution `μ` satisfying `μ_min > 1 / 10`,
   `C([P_C^n, 1/100]) = Θ(n · C̄([P_C, 1/(200n)]))` and `C([P_C^n, 1/100]) = Θ(n · C̄([P_C, 0]))`.
   For classical distributional problems (`C = D`), the support bound `|supp μ| < 1 / μ_min < 10`
   caps zero-error elimination depth at `|supp μ| - 1 ≤ 8` (`worst_zero_le_card_support_sub_one`),
   so both equations of Corollary 3 hold for *all* stochastic classical oracles with `[P_D, 0] ≠ ∅`
   (`cor_direct_sum_worst_d`), and the `O(·)` upper bounds hold for both `D` and `QD`
   (`cor_direct_sum_worst_upper_qd`). However, in the quantum model `C = QD`, an oracle on `|Θ| = 2`
   with uniform prior (`μ_min = 1 / 2 > 1 / 10`) can answer a Pauli-`Z`-basis query by dephasing
   with bias `99 / 100` (giving `QD([P_{QD}^1, 1/100]) ≤ 1`) while answering a rotated-register
   query by a tiny unitary rotation of angle `π / (2 N)` (requiring `Ω(N)` expected queries to
   achieve exact orthogonality at zero error). Theorem
   `Papers.arxiv_2408_15570.not_cor_direct_sum_worst_zero_qd` negates the claimed universal `Ω(·)`
   lower bound under standard Lean axioms, backed by the family witness
   `Papers.arxiv_2408_15570.hybridRotZDistProblem_witness` showing that for every `B ≥ 1`,
   `hybridRotZDistProblem (128 * B)` satisfies all standing hypotheses (`|Θ| = 2 < ∞`,
   `IsNontrivialDist P.dist`, `1 / 10 < minSupportProb P.dist`, `(P.feasible 0).Nonempty`) with
   `P.worstJoint 1 (1 / 100) ≤ 1` and `(B : ℝ) ≤ P.exp 0`. Downstream results not formalized
   (depend on this Corollary 3 claim): None.
3. **Total vs. promise Boolean query separation in Corollary 1 (`Introduction.tex:171–177`,
   `Preliminaries.tex:131, 134`, `arXiv:2408.15570v1`)**: Corollary 1 cites Ambainis et al. (`ABB+16`)
   for `R̄([f, 0]) = Õ(√Det(f))`, which holds for promise Boolean functions (whose inclusion in the
   query-complexity framework is explicitly noted in `Preliminaries.tex:131, 134`), whereas for
   total Boolean functions the complete binary AND–OR tree achieves `R̄([f, 0]) = O(Det(f)^{0.7537})`
   (and `R̄([f, 0]) = Ω(√Det(f))` is tight up to polynomial exponent `0.7537` vs `0.5`). We formalize
   both `cor_separation_fknn_total` (on total Boolean functions via upstream
   `Cslib.QueryComplexity.andOrTree`, which also suffices to refute Blais and Brody's open question
   for total Boolean functions at constant error `ε = 1 / 3` in `not_blais_brody_question`) and
   `cor_separation_fknn_promise` (achieving the exact quadratic `Θ(√Det(f))` vs `Det(f)` separation
   on promise Boolean functions).
