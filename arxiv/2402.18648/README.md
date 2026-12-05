# Linear gate bounds against natural functions for position-verification (`arXiv:2402.18648`)

Lean 4 (`v4.36.0`) formalization of:

> Vahid Asadi, Richard Cleve, Eric Culf, and Alex May,
> *Linear gate bounds against natural functions for position-verification*,
> `arXiv:2402.18648`, DOI `10.22331/q-2025-01-21-1604`.

All definitions, lemmas, theorems, corollaries, and the Section 5.3 garden-hose bounds from
`main.tex` are formalized inside `namespace Papers.arxiv_2402_18648`
and proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s, zero megatheorems, and zero additional axioms. Four minor
parameter/statement refinements identified during formalization are proved with explicit
counterexamples and sharp repaired theorems below (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Linear gate bounds against natural functions for position-verification*
- **Author(s)**: Vahid Asadi, Richard Cleve, Eric Culf, Alex May
- **Copyright**: Copyright © 2024 Vahid Asadi, Richard Cleve, Eric Culf, Alex May (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.18648 (`arXiv:2402.18648`); DOI: https://doi.org/10.22331/q-2025-01-21-1604
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Contents |
| :--- | :--- |
| [PurifiedDistance.lean](Papers/arxiv_2402_18648/PurifiedDistance.lean) | Binary entropy `h(x)`, purified distance `P(ρ, σ)`, pure-state fidelity/triangle inequality, mixture averaging bound, Kraus quantum channels (`QuantumChannel`), Stinespring dilation |
| [EntropyInequalities.lean](Papers/arxiv_2402_18648/EntropyInequalities.lean) | Conditional von Neumann entropy `H(A \| B)`, data processing, strong subadditivity, complementary information tradeoff (`thm:CIT`), Alicki–Fannes–Winter continuity (`eq:condentropycont`) |
| [Communication.lean](Papers/arxiv_2402_18648/Communication.lean) | Quantum instruments, `SMP*` (`def:SMP`), one-way (`def:onewaycc`), and interactive two-way (`C*_ε`, `C*_{ε, worst}`) complexity, `eq:smpandoneway`, and interactive leaf factorization |
| [DualPolynomial.lean](Papers/arxiv_2402_18648/DualPolynomial.lean) | Quadratic-node Lagrange dual polynomial for `OR_m` (used unconditionally for Razborov's bound) |
| [FBB84.lean](Papers/arxiv_2402_18648/FBB84.lean) | Section 3 qubit `f`-BB84 (`def:qubitfbb84`, `def:01setBB84`, `lemma:condentropybounds` + sharpness counterexample, `lemma:fBB84emptyintersection`) |
| [FRouting.lean](Papers/arxiv_2402_18648/FRouting.lean) | Section 4 qubit `f`-routing (`def:qubitfrouting`, `def:01setrouting`, `lemma:Plowerbound`, `lemma:fRemptyintersection`) |
| [InnerProductBound.lean](Papers/arxiv_2402_18648/InnerProductBound.lean) | Factorization-norm correlation bound for interactive protocols, `C*_ε(IP_n) ≥ n + 2 log₂(1 - 2 ε)`, Cleve–van Dam–Nielsen–Tapp (1998), Nayak–Salzman (2002), `cor:smpbound` |
| [DisjointnessBound.lean](Papers/arxiv_2402_18648/DisjointnessBound.lean) | Uniform-distribution `Disj_n` counterexamples (`C*_ε = 0`, `SMP*_{(ε,δ)} = 0`) and Razborov (2003) worst-case `Ω(√n)` bound via Sherstov's pattern-matrix method |
| [Reduction.lean](Papers/arxiv_2402_18648/Reduction.lean) | Section 5.1 adaptive circuit model over 4-element gate sets (`{T, X, Z, CNOT}`) + computational-basis measurements, `PVProtocol`, and Theorem `thm:reduction` (`eq:fRgatelowerbound`) |
| [ExplicitBounds.lean](Papers/arxiv_2402_18648/ExplicitBounds.lean) | Section 5.2 explicit gate lower bounds for `IP_n` and `Disj_n`, sharpness witnesses, uniform counterexamples, and non-degenerate non-vacuity witness |
| [GardenHoseModel.lean](Papers/arxiv_2402_18648/GardenHoseModel.lean) | Section 5.3 two-qubit Bell-basis measurements, non-adaptive `GardenHoseProtocol`, lower bound `2 log₂(q) · C_M ≥ n`, and 6-hose permutations `A, B, F, S_i` |
| [Teleportation.lean](Papers/arxiv_2402_18648/Teleportation.lean) | Pointwise multi-hop quantum Bell teleportation engine and `12 n`-EPR-pair protocol `ipGardenHoseProtocol` |
| [GardenHose.lean](Papers/arxiv_2402_18648/GardenHose.lean) | Section 5.3 exact (`0`-error) `12 n`-EPR-pair garden-hose upper bound for `IP_n` |

## Upstream Reuse

The formalization directly reuses canonical definitions and theorems from `Mathlib` and
`Cslib` / `CslibFrontier`, including:
- `Cslib.Quantum.IsDensityMatrix`, `pureState`, `partialTraceLeft`, `partialTraceRight`,
  `rootFidelity`, `traceDistance`, `vonNeumannEntropy`, `relativeEntropy`, `classicalQuantumState`,
  `holevoInformation`, `mutualInfo_measureDensity_le_holevoInformation`, `bell`,
  `Gate.hadamardMatrix`, `POVM`, and `POVM.measureDensity` (`CslibFrontier.Foundations.Quantum.*`);
- `Cslib.BitString`, `signVal`, `chi`, `fourierCoeff`, `lowDegree`, `layerAverage`, and
  `Cslib.Communication.disjointness` (`CslibFrontier.Foundations.BooleanAnalysis.*`,
  `Cslib.Computability.Communication.*`);
- `Cslib.Probability.PMF` entropy and Fano's inequality (`CslibFrontier.Probability.Entropy.Fano`);
- `Real.binEntropy`, `Real.logb`, `Matrix.PosSemidef`, `CFC.sqrt`, `Lagrange.basis` (`Mathlib`).

## Correspondence with `main.tex`

| Paper item (`main.tex` line) | Lean declaration(s) in `Papers.arxiv_2402_18648` | Status |
| :--- | :--- | :--- |
| §2.1 Binary entropy, purified distance, channels | `binaryEntropy`, `purifiedDistance`, `QuantumChannel`, `purifiedDistance_triangle`, `sum_mul_purifiedDistance_pureState_le` | Faithful |
| Theorem 1 (`thm:CIT`, L452) | `complementary_information_tradeoff_mixed` | Faithful (proved unconditionally) |
| Theorem 2 (`eq:condentropycont`, L463) | `condEntropy_continuity` | Faithful (proved unconditionally) |
| Definition (`def:SMP`, L500) | `EntangledSMPProtocol`, `smpStarComplexity` | Faithful |
| Definition (`def:onewaycc`, L517) | `EntangledOneWayProtocol`, `oneWayStarComplexity` | Faithful |
| Eq. (`eq:smpandoneway`, L533) & Remark (L539) | `oneWayStarComplexity_le_smpStarComplexity`, `twoWayStarComplexity_le_oneWayStarComplexity`, `EntangledOneWayProtocol.toTwoWay_isAvgCorrect` | Faithful |
| Definition (`def:qubitfbb84`, L574) | `bb84Proj`, `fbb84SuccessProb`, `FBB84CorrectOn` | Faithful |
| Definition (`def:01setBB84`, L736) | `fbb84Set0`, `fbb84Set1` | Faithful |
| Lemma (`lemma:condentropybounds`, L744) | `fbb84_condEntropy_bounds_zero`, `fbb84_condEntropy_bounds_one`, `fbb84_condEntropy_bounds_counterexample` | Repaired (`ε ≤ 1/2`; see Note 1) |
| Lemma (`lemma:fBB84emptyintersection`, L780) | `fbb84_traceDistance_lower_bound`, `binaryEntropy_011_lt_half`, `fbb84_disjoint_sets` | Faithful |
| Definition (`def:qubitfrouting`, L837) | `froutingError0`, `froutingError1`, `FRoutingCorrectOn` | Faithful |
| Definition (`def:01setrouting`, L875) | `froutingSet0`, `froutingSet1` | Faithful |
| Lemma (`lemma:Plowerbound`, L1002) | `frouting_purifiedDistance_lower_bound`, `frouting_purifiedDistance_ge_sqrt_three_div_two` | Faithful |
| Lemma (`lemma:fRemptyintersection`, L1031) | `frouting_disjoint_sets` | Faithful |
| Theorem (`thm:reduction` / `eq:fRgatelowerbound`, L1064) | `PVProtocol`, `frouting_reduction_to_smpStar`, `fbb84_reduction_to_smpStar`, `frouting_reduction_to_smpStar_noMeas`, `fbb84_reduction_to_smpStar_noMeas` | Faithful (plus `C_M = 0` refinement) |
| Lemma (Cleve et al. 1998, L1126) | `cleve_ip_lower_bound` | Faithful (proved unconditionally) |
| Lemma (Nayak–Salzman 2002, L1133) | `twoWay_ip_lower_bound`, `nayak_salzman_ip_lower_bound` | Faithful (proved unconditionally) |
| Corollary (`cor:smpbound`, L1140) | `smpStar_ip_lower_bound`, `smpStar_ip_lower_bound_zero_err` | Faithful |
| Theorem (`eq:fRgatelowerboundexplicit`, L1149) | `frouting_ip_gate_lower_bound`, `fbb84_ip_gate_lower_bound`, `frouting_ip_gate_lower_bound_noMeas`, `fbb84_ip_gate_lower_bound_noMeas`, `frouting_ip_half_fraction_zero_gates` | Repaired (`ε'' = δ + (1-δ)(ε/ε₀) < 1/2`; see Note 2) |
| Corollary (Disjointness, L1160) | `frouting_disj_uniform_counterexample`, `fbb84_disj_uniform_counterexample`, `twoWay_disj_uniform_eq_zero`, `smpStar_disj_uniform_eq_zero`, `razborov_disj_worst_lower_bound`, `frouting_disj_worst_gate_lower_bound`, `fbb84_disj_worst_gate_lower_bound` | Repaired (worst-case `δ = 0`; see Note 3) |
| §5.3 Garden-hose lower bound (L1185) | `GardenHoseProtocol`, `gardenHose_ip_lower_bound` | Faithful |
| §5.3 6-hose permutations & upper bound (L1187-1210) | `permA`, `permB`, `permF`, `stepPerm`, `ipHosePerm_apply_zero`, `ipGardenHoseProtocol`, `gardenHose_ip_upper_bound`, `gardenHose_ip_upper_bound_paper_counts` | Faithful (see Note 4) |

## Formalization Notes

During formalization of `arXiv:2402.18648`, four parameter/statement refinements in
`main.tex` were identified, each paired with a compiling witness
theorem under standard Lean axioms and a sharp repaired theorem:

1. **Range of `ε` in Lemma `lemma:condentropybounds` (`main.tex:744-758`, `arXiv:2402.18648`).**
   Definition `def:01setBB84` allows any `ε ∈ [0, 1]`, and the proof of `lemma:condentropybounds`
   applies monotonicity of binary entropy `h(x)` to replace Fano's bound `h(p_err)` by `h(ε)`,
   which holds on `[0, 1/2]` but reverses on `(1/2, 1]`. For every `ε ∈ (1/2, 1]` and nonempty
   `M, M'`, the pure product state `|+⟩_R ⊗ |m₀⟩_M ⊗ |m'₀⟩_{M'}` lies in `S^ε_0` yet satisfies
   `H(Z | M) = 1 > h(ε)` (`Papers.arxiv_2402_18648.fbb84_condEntropy_bounds_counterexample`).
   Restricting to `ε ≤ 1/2` (which covers all downstream uses since `lemma:fBB84emptyintersection`
   requires `ε < 0.11`) yields the repaired statements `fbb84_condEntropy_bounds_zero` and
   `fbb84_condEntropy_bounds_one`.

2. **Composed effective error `ε''` and threshold `ε'' < 1/2` in Theorem `eq:fRgatelowerboundexplicit` (`main.tex:1149-1156`, `arXiv:2402.18648`).**
   In line 1155, combining `thm:reduction` (`ε' = ε / ε₀`, with `ε₀ = 0.11` for `f`-BB84 and
   `ε̃₀ = √3 / 4` for `f`-routing) with `eq:smpandoneway` (`δ + (1 - δ) · ε'`) yields the composed
   effective error `ε'' = δ + (1 - δ) · (ε / ε₀)` rather than `δ + (1 - δ) · ε`, and `log₂(1 - 2 ε'')`
   requires `ε'' < 1/2`. The threshold `ε'' < 1/2` is sharp: at `δ = 1/2` and `ε = 0`, the trivial
   `0`-gate, `0`-measurement `q = 1` protocol that keeps `Q` at Alice succeeds with error `0` on
   all of `IP_n⁻¹(0)` of cardinality `(4^n + 2^n)/2 ≥ (1/2) · 4^n`
   (`Papers.arxiv_2402_18648.frouting_ip_half_fraction_zero_gates`). The repaired theorems
   `frouting_ip_gate_lower_bound` and `fbb84_ip_gate_lower_bound` establish the bound for all
   `ε'' < 1/2`, and in the measurement-free case (`C_M = 0`), `frouting_ip_gate_lower_bound_noMeas`
   and `fbb84_ip_gate_lower_bound_noMeas` recover the sharper parameter `ε' = δ < 1/2`.

3. **Uniform vs. worst-case error in the Disjointness Corollary (`main.tex:1160-1167`, `arXiv:2402.18648`).**
   Line 1161 contains a minor typographical slip writing `IP` in place of `Disj` for `f`-routing.
   More substantively, Razborov's `Ω(√n)` lower bound (`razborov2003quantum`) applies in the
   worst-case model (`δ = 0`, i.e., error bounded on every input), not under the uniform input
   distribution with fixed `δ > 0`: since `|{x, y : Disj_n(x, y) = 1}| = 3^n` out of `4^n` pairs,
   for any fixed `δ > 0` and all sufficiently large `n` (with `(3/4)^n ≤ δ`), constant-`false`
   protocols achieve `C*_ε(Disj_n) = 0` (`twoWay_disj_uniform_eq_zero`), `SMP*_{(ε,δ)}(Disj_n) = 0`
   (`smpStar_disj_uniform_eq_zero`), `0`-gate `0`-measurement `f`-routing
   (`frouting_disj_uniform_counterexample`), and `0`-gate `1`-measurement `f`-BB84
   (`fbb84_disj_uniform_counterexample`). Restricting to worst-case correctness (`δ = 0`) with
   `ε / ε₀ < 1/2` recovers the `Ω(√n)` lower bounds unconditionally
   (`razborov_disj_worst_lower_bound`, `frouting_disj_worst_gate_lower_bound`, and
   `fbb84_disj_worst_gate_lower_bound`).

4. **Measurement count in the Section 5.3 garden-hose construction (`main.tex:1187, 1209`, `arXiv:2402.18648`).**
   Line 1187 states `30n` measurements while line 1209 states `24n` measurements for `12n` EPR
   pairs. Merging adjacent permutations on Alice's side (`A^{x_{i+1}} A^{x_i}`) and on Bob's side
   (`B^{y_i} F B^{y_i}`), and using one unused EPR pair from block `0` to route `IP_n = 1` to Bob
   with zero round-1 quantum communication, our exact protocol `ipGardenHoseProtocol n` uses `12n`
   EPR pairs (`q = 12n + 1` qubits per side) and `12n - 8 ≤ 12n` (for `n ≥ 1`, and `0` for `n = 0`)
   pairwise disjoint two-qubit Bell-basis measurements, simultaneously satisfying both `≤ 24n` and
   `≤ 30n` (`gardenHose_ip_upper_bound`, `gardenHose_ip_upper_bound_paper_counts`).
