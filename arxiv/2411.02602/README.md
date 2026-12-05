# Quantum Approximate Counting with Additive Error: Hardness and Optimality (`arXiv:2411.02602`)

Lean 4 (`v4.36.0`) formalization of Mason L. Rhodes, Sam Slezak, Anirban Chowdhury, and Yiğit
Subaşı, *"Quantum Approximate Counting with Additive Error: Hardness and Optimality"*
(`arXiv:2411.02602`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

All declarations live strictly inside `namespace Papers.arxiv_2411_02602` and are re-exported
through [`Papers/arxiv_2411_02602.lean`](Papers/arxiv_2411_02602/).

## Source & Attribution

- **Title**: *Quantum Approximate Counting with Additive Error: Hardness and Optimality*
- **Author(s)**: Mason L. Rhodes, Sam Slezak, Anirban Chowdhury, Yiğit Subaşı
- **Copyright**: Copyright © 2024 Mason L. Rhodes, Sam Slezak, Anirban Chowdhury, Yiğit Subaşı (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.02602 (`arXiv:2411.02602`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

This package formalizes all seven definitions, both main lemmas (Appendices A and B), and all four
main theorems of `arXiv:2411.02602` on canonical `Cslib`, `CslibFrontier`, and `Mathlib` quantum
circuit, spectral-operator, and Turing/oracle complexity carriers:

- **Theorem 1 (`BQP = BPP^A`)**: Exact equality between `PromiseBQP` and `⋃_{V,c,s} BPP^A` for
  additive-error `#BQP` counting oracles with normalization `2^{w(n)}`
  (`theorem1_BQP_eq_BPP_sharpBQP_oracle`), via a telescoping affine-shift `P^A` reduction
  (`theorem1_BQP_subset_P_oracle`) and a reversible/deferred-measurement quantum circuit simulator
  for adaptive probabilistic oracle machines (`theorem1_BPP_oracle_subset_BQP`).
- **Theorem 2 (`#BQP`-hardness below `2^{w}`)**: Additive-error `#BQP` approximation at
  normalization `2^{c w(n)}` with `1 - c = Ω(poly(n)⁻¹)` is `#BQP`-hard via witness padding
  (`theorem2_sharpBQP_hard`), accompanied by a compiling witness (`theorem2_line346_counterexample`)
  for the sharp padding threshold.
- **Theorem 3 (Classical additive approximation via `{Toffoli, H, S}` path sums)**:
  Reduction of `{Toffoli, H, S}` verifier traces to `GapP` (`thsPathTraceGap_mem_GapP`) and
  polynomial-time randomized classical additive approximation at normalization
  `2^{2 t_r (w_r + a_r) - (a_r + 1) - h_r}` (`theorem3_classical_trace_approx`,
  `theorem3_classical_additive_approx`), with compiling witnesses for the gate-count vs. depth and
  asymptotic-regime nuances noted below.
- **Theorem 4 (`DQC₁` and log-ancilla `#BQP` additive approximations)**:
  Proves `DQC₁ ⊆ P^A ⊆ BPP^A` (`theorem4_DQC1_subset_P_oracle`,
  `theorem4_DQC1_subset_BPP_oracle`), `BPP^A = BPP^{DQC₁}` (`theorem4_BPP_oracle_eq_BPP_DQC1`)
  using Bernstein–Chebyshev polynomial singular-value filtering in `O(log |x|)`-ancilla quantum
  walk circuits (`chebWalkFamily`, `simLogAncillaApprox`), and the exact equivalence
  `DQC₁ = BPP^A ↔ BPP^{DQC₁} ⊆ DQC₁` (`theorem4_DQC1_eq_BPP_oracle_iff`), plus joint non-vacuity
  (`nonvacuous_PromiseDQC1_and_BPPWithDQC1`).
- **Appendices A & B (Lemmas 1 and 2)**:
  Input-dependent gap `#BQP` inclusion and amplification refinement
  (`lemma1_sharpBQP_subset_inputGap`, `lemma1_dyadic_shift_mem_sharpBQP`,
  `lemma1_inputGap_refinement_sharpBQP`) and `BQP`-completeness of Average Accept Probability of
  Verifier Circuits (`lemma2_avgAcceptProb_mem_PromiseBQP`,
  `lemma2_avgAcceptProb_PromiseBQPHard`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2411_02602.lean` | Public umbrella re-exporting all 21 submodules |
| `Papers/arxiv_2411_02602/Defs.lean` | Definitions 1–7, `UniformTHSVerifierFamily`, `InputGeneratedCircuitFamily`, oracle classes |
| `Papers/arxiv_2411_02602/SpectralAndGap.lean` | Spectral eigenvalue-count monotonicity, affine shifts, `PromiseQMAOp` equivalence |
| `Papers/arxiv_2411_02602/AvgAcceptAndHardness.lean` | EPR average-accept circuit, Lemma 2, witness padding, Theorem 2 & witness |
| `Papers/arxiv_2411_02602/MarriottWatrousSpectral.lean` | Jordan-block invariant subspaces and binomial tail for Marriott–Watrous amplification |
| `Papers/arxiv_2411_02602/MarriottWatrousCircuit.lean` | Reversible alternating projection and majority-check circuits |
| `Papers/arxiv_2411_02602/MarriottWatrous.lean` | `strongAmplify` & `strongAmplifyPostproc` exponential spectral gap amplification |
| `Papers/arxiv_2411_02602/AffineShift.lean` | `affineShiftTailCodes`, `shiftAffineVerifier`, `castQubitsEquiv`, exact spectrum shift |
| `Papers/arxiv_2411_02602/Lemma1.lean` | `shiftAffineDQC1` and Lemma 1 (`SharpBQP` vs. `SharpBQPInputGap`) & witness |
| `Papers/arxiv_2411_02602/THSPathSum.lean` | `{Toffoli, H, S}` path-sum expansion and exact trace-gap identity |
| `Papers/arxiv_2411_02602/Theorem3Classical.lean` | `GapP` membership, classical sampler, Theorem 3 & three parameter-boundary witnesses |
| `Papers/arxiv_2411_02602/Theorem1BQP.lean` | Rational decoding, `telescopingTraceProg`, Theorem 1 forward (`BQP ⊆ P^A ⊆ BPP^A`) |
| `Papers/arxiv_2411_02602/OracleCoupling.lean` | Memoized oracle coupling, `quantumSampler`, concentration bounds |
| `Papers/arxiv_2411_02602/DeferredMeasurement.lean` | Deferred-measurement wire-isolation and quantum block probability laws |
| `Papers/arxiv_2411_02602/OracleReplay.lean` | Polynomial-time history replay and query-buffer preparation functions |
| `Papers/arxiv_2411_02602/ReversibleBlocks.lean` | Shifted multi-output reversible blocks and multi-block measurement laws |
| `Papers/arxiv_2411_02602/SimLayout.lean` | Uniform wire layout `SimLayout` and replay-step alignment for Theorem 1 |
| `Papers/arxiv_2411_02602/Theorem1OracleSim.lean` | Full adaptive `BPP^A ⊆ BQP` simulation and Theorem 1 equality `BQP = BPP^A` |
| `Papers/arxiv_2411_02602/Theorem4ChebyshevDQC1.lean` | Controlled Szegedy/QSVT Chebyshev walk `chebWalkFamily` with `O(log |x|)` ancillas |
| `Papers/arxiv_2411_02602/Theorem4BernsteinCheb.lean` | Exact polynomial-time Bernstein–Chebyshev coefficients and `ℓ¹` / uniform bounds |
| `Papers/arxiv_2411_02602/Theorem4ForwardDQC1.lean` | Deterministic oracle reduction, Theorem 4 forward (`DQC₁ ⊆ P^A`, `BPP^{DQC₁} ⊆ BPP^A`) |
| `Papers/arxiv_2411_02602/Theorem4DQC1.lean` | Eq. (431) sandwich, `BPP^A = BPP^{DQC₁}`, Theorem 4 conditional equivalence & witnesses |

## Paper-to-Lean Fidelity Table

| Source label (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2411_02602` | Module | Status |
| :--- | :--- | :--- | :--- |
| Def. 1 (`def:QMA`, L102–109) | `PromiseQMAOp`, `PromiseQMAOpAny` | `Defs.lean`, `SpectralAndGap.lean` | Faithful |
| Def. 2 (`def:sharp-BQP`, L132–138) | `countEigenvaluesGe`, `sharpBQPInterval`, `SharpBQP`, `SharpBQPTHS` | `Defs.lean` | Faithful |
| Def. 3 (`BQP`, L152–158) | `PromiseBQPWithGap`, `PromiseBQP` | `Defs.lean`, `Theorem1BQP.lean` | Faithful |
| Def. 4 (`def:dqc1`, L165–172) | `InputGeneratedCircuitFamily`, `IsLogAncilla`, `normTrace`, `PromiseDQC1` | `Defs.lean` | Faithful |
| Def. 5 (`def:additive-error-approximations`, L186–192) | `IsAdditiveApprox`, `ValidSharpBQPApprox`, `ValidLogAncillaApprox`, `ValidDQC1Trace` | `Defs.lean` | Faithful |
| Def. 6 (`def:sharp-BQP-new`, L244–250) | `HasInputInversePolyGap`, `sharpBQPInputInterval`, `SharpBQPInputGap` | `Defs.lean` | Faithful |
| Def. 7 (`def:avg-accp-verifier-circ`, L254–261) | `verifierAvgAcceptProb`, `avgAcceptProb` | `Defs.lean` | Faithful |
| Thm. 1 (`thm:BPPA-BQP`, L202–204, L265–332) | `theorem1_BQP_subset_P_oracle`, `theorem1_BQP_subset_BPP_oracle`, `theorem1_BPP_oracle_subset_BQP`, `theorem1_BQP_eq_BPP_sharpBQP_oracle` | `Theorem1BQP.lean`, `Theorem1OracleSim.lean` | Faithful |
| Thm. 2 (`thm:better-u-is-sharpBQP-hard`, L210–213, L333–348) | `theorem2_sharpBQP_hard`, `theorem2_sharpBQP_hard_const`, `theorem2_line346_counterexample` | `AvgAcceptAndHardness.lean` | Repaired (see Note 1) |
| Thm. 3 (`thm:classical-approx-sharpBQP`, L219–221, L350–397) | `thsPathTraceGap_mem_GapP`, `theorem3_classical_trace_approx`, `theorem3_classical_additive_approx`, `theorem3_depth_counterexample`, `theorem3_line392_counterexample`, `theorem3_zero_witness_ancilla_counterexample` | `THSPathSum.lean`, `Theorem3Classical.lean` | Repaired (see Note 3) |
| Thm. 4 (`thm:BPPA-DQC1`, L228–230, L399–478) | `theorem4_DQC1_subset_P_oracle`, `theorem4_DQC1_subset_BPP_oracle`, `theorem4_BPP_DQC1_subset_BPP_oracle`, `theorem4_BPP_oracle_subset_BPP_DQC1`, `theorem4_BPP_oracle_eq_BPP_DQC1`, `theorem4_DQC1_eq_BPP_oracle_iff`, `qsvt_trace_sandwich_eq431`, `theorem4_line421_singular_value_counterexample`, `theorem4_literal_V_oracle_contains_BQP`, `nonvacuous_PromiseDQC1_and_BPPWithDQC1` | `Theorem4ForwardDQC1.lean`, `Theorem4DQC1.lean` | Repaired / Qualified (see Note 4) |
| Lem. 1 (`lem:equiv-sharp-QP-defs`, L528–539) | `lemma1_sharpBQP_subset_inputGap`, `lemma1_dyadic_shift_mem_sharpBQP`, `lemma1_inputGap_refinement_sharpBQP`, `lemma1_qsvt_strict_subset_counterexample` | `Lemma1.lean` | Repaired (see Note 2) |
| Lem. 2 (`lem:avg-accept-verifer-circ-BQP-comp`, L546–567) | `lemma2_avgAcceptProb_mem_PromiseBQP`, `lemma2_avgAcceptProb_PromiseBQPHard` | `AvgAcceptAndHardness.lean` | Faithful |

## Formalization Notes

During formalization of `arXiv:2411.02602`, several subtle boundary conditions and proof-step
discrepancies in the compiled TeX were identified and addressed with compiling witness theorems
under standard Lean axioms:

1. **Theorem 2 witness-padding threshold (`main.tex:346`, `arXiv:2411.02602`)**:
   The proof chooses `l > w / (1 - c) + 1` to obtain additive error `2^{w - (1 - c) l} < 1/2`.
   When `1 - c < 1`, this literal bound only yields `2^{w - (1 - c) l} < 2^{-(1 - c)}`, which
   can strictly exceed `1/2` (witnessed by
   `Papers.arxiv_2411_02602.theorem2_line346_counterexample` at `w_r = 1`, `c = 99/100`,
   `l = 102`, giving `l > w_r / (1 - c) + 1 = 101` yet `2^{w_r - (1 - c) l} = 2^{-1/50} > 1/2`).
   Replacing the threshold by `l > (w + 1) / (1 - c)` yields error `< 1/2` and establishes
   `#BQP`-hardness for all `c(n)` with `1 - c(n) = Ω(poly(n)⁻¹)` in
   `Papers.arxiv_2411_02602.theorem2_sharpBQP_hard` (and constant `c < 1` in
   `Papers.arxiv_2411_02602.theorem2_sharpBQP_hard_const`).

2. **Lemma 1 amplification and relational interval equality (`main.tex:528-539`, `arXiv:2411.02602`)**:
   While `SharpBQP ⊆ SharpBQPInputGap` holds identically
   (`Papers.arxiv_2411_02602.lemma1_sharpBQP_subset_inputGap`), amplifying a verifier's gap from
   `(c(x), s(x))` to fixed `(c'(|x|), s'(|x|))` maps eigenvalues inside `(s(x), c(x))` strictly
   above `c'(|x|)` or strictly below `s'(|x|)`, producing a strict subset of `r(x)` rather than
   exact relational equality `r'(x) = r(x)` (witnessed by
   `Papers.arxiv_2411_02602.lemma1_qsvt_strict_subset_counterexample`). The formalization proves
   both the exact dyadic-shift containment (`Papers.arxiv_2411_02602.lemma1_dyadic_shift_mem_sharpBQP`)
   and the sharp interval-refinement reduction
   (`Papers.arxiv_2411_02602.lemma1_inputGap_refinement_sharpBQP`), which suffices for all
   relational and oracle applications in the paper.

3. **Theorem 3 gate count vs. circuit depth and boundary regimes (`main.tex:220, 356, 380, 392`, `arXiv:2411.02602`)**:
   - `main.tex:220` states `t_r` as circuit *depth*, whereas `main.tex:144` and the path-sum
     proof (`main.tex:356`) use `t_r` as the total gate count. Because a depth-1 circuit on
     `w + a` qubits can contain up to `w + a` gates, substituting depth for gate count fails
     (witnessed by `Papers.arxiv_2411_02602.theorem3_depth_counterexample`).
   - `main.tex:380` writes `|y| = n + a - 1`, which requires at least one witness or ancilla
     qubit (`w + a ≥ 1`; witnessed for the degenerate `w = a = 0` case by
     `Papers.arxiv_2411_02602.theorem3_zero_witness_ancilla_counterexample`).
   - `main.tex:392` claims `2^{n - N^* + h} = O(poly(|x|)^{-1})` for `h ≤ t_r`, which fails on
     small parameters such as `w = 1, a = 0, t_r = 1, h = 1` (witnessed by
     `Papers.arxiv_2411_02602.theorem3_line392_counterexample`).
   Using total gate count `t_r`, `Papers.arxiv_2411_02602.theorem3_classical_trace_approx` holds
   unconditionally for all valid `{Toffoli, H, S}` circuits with `1 ≤ V.gateCount x.length`,
   whereas `Papers.arxiv_2411_02602.theorem3_classical_additive_approx` establishes the
   Definition 5 `IsAdditiveApprox` bound under the additional bias-regime hypotheses `hbias_c`,
   `hbias_s`, and `hscale` (requiring `(1 - c) 2^w ≤ (ε / 2) u` and `s 2^w ≤ (ε / 2) u`).

4. **Theorem 4 singular-value threshold, input-generated circuits, and oracle closure (`main.tex:228-230, 421, 426, 440-443`, `arXiv:2411.02602`)**:
   - **Singular-value threshold (`main.tex:421, 426`)**: The proof sets the QSVT singular-value
     threshold to `t = (s + c) / 2` and omits the square in `main.tex:426`. Since the singular
     values of `⟨1| D |0^a⟩` are the *square roots* `√λ_i` of eigenvalues of `𝒟_x`, thresholding at
     `(s + c) / 2` misclassifies eigenvalues near `s` whenever `√s > (s + c) / 2` (witnessed by
     `Papers.arxiv_2411_02602.theorem4_line421_singular_value_counterexample` at `s = 1/4,
     c = 1/3`). Thresholding at `(√s + √c) / 2` (equivalently squaring eigenvalues directly via
     Chebyshev polynomials in `𝒟_x`) restores Eq. (431)
     (`Papers.arxiv_2411_02602.qsvt_trace_sandwich_eq431`).
   - **Uniform verifier vs. input-generated log-ancilla circuits (`main.tex:229, 443`)**: While
     the statement of Theorem 4 (`main.tex:229`) writes a uniform verifier family `V^{r,(n)}` with
     `a_r(n) = O(log w_r(n))`, the proof (`main.tex:407, 443`) works with input-generated
     log-ancilla circuits `D^{r,(x)}` (Definition 4). As witnessed by
     `Papers.arxiv_2411_02602.theorem4_literal_V_oracle_contains_BQP`, every problem in `BQP` is
     already decided in `P^A` using a single query to a uniform verifier `V` with `0` witness
     qubits and `0` ancillas on all lengths `≥ 1` (by padding `x` to length `≥ width(|x|)`).
     Formalizing the oracle with `InputGeneratedCircuitFamily` (`ValidLogAncillaApprox`) faithfully
     captures the intended `DQC₁` model of Section 4.1.
   - **Single-query `DQC₁` simulation vs. adaptive `BPP^A` (`main.tex:229, 440-441`)**: Simulating
     each individual `A`-query in `DQC₁` unconditionally establishes `BPP^A = BPP^{DQC₁}`
     (`Papers.arxiv_2411_02602.theorem4_BPP_oracle_eq_BPP_DQC1`) together with `DQC₁ ⊆ P^A ⊆ BPP^A`
     (`Papers.arxiv_2411_02602.theorem4_DQC1_subset_P_oracle`,
     `Papers.arxiv_2411_02602.theorem4_DQC1_subset_BPP_oracle`). Whether adaptive `BPP` access to
     a `DQC₁` trace oracle collapses to a single `DQC₁` circuit (`BPP^{DQC₁} ⊆ DQC₁`) is recorded
     precisely by `Papers.arxiv_2411_02602.theorem4_DQC1_eq_BPP_oracle_iff` (`DQC₁ = BPP^A ↔
     PromiseBPPWithDQC1 ⊆ PromiseDQC1`).

## Upstream Libraries Reused

This formalization builds directly on canonical definitions and theorems from:

- **`Cslib` & `CslibFrontier`**: quantum circuits and acceptance operators (`UniformCircuitFamily`,
  `UniformVerifierFamily`, `Circuit.ofCodes`, `GateCode`, `embedState`, `restrictOutcomes`,
  `measureProb`), reversible classical compilation (`CslibFrontier.Computability.Circuit.Quantum.Reversible.*`),
  polynomial-time computability and encodings (`ComputableInPolyTime`, `encBits`, `encUnary`,
  `encRat`, `encPair`, `encGateCode`, `CslibFrontier.Tactic.PolyTime`), complexity classes
  (`PromiseProblem`, `PromiseBQP`, `PromiseBQPWithGap`, `SharpP`, `GapP`), and probabilistic
  oracle computation (`WordOracleComp`, `ProbOracleComp`, `IsOraclePPTOn`, `OpenOracleSimulation`).
- **`Mathlib`**: finite-dimensional spectral theory (`LinearMap.IsSymmetric.eigenvectorBasis`,
  `IsPositive`, `LinearMap.trace`), Chebyshev polynomials (`Polynomial.Chebyshev`), probability
  mass functions (`PMF`), and real/complex analysis.
