# Quantum Evolutionary Algorithm for TSP Combinatorial Optimisation Problem (`arXiv:2409.13788v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical model, quantum gates, combinatorial TSP
formulation, evolutionary operators, and geometric optimality criteria in *"Quantum evolutionary
algorithm for TSP combinatorial optimisation problem"* by Yijiang Ma and Tan Chye Cheah
(`arXiv:2409.13788v1`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorem axioms.

## Source & Attribution

- **Title**: *Quantum evolutionary algorithm for TSP combinatorial optimisation problem*
- **Author(s)**: Yijiang Ma, Tan Chye Cheah
- **Copyright**: Copyright © 2024 Yijiang Ma, Tan Chye Cheah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.13788v1 (`arXiv:2409.13788v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The source preprint `arXiv:2409.13788v1` is primarily an empirical comparison of a classically
simulated Quantum Genetic Algorithm (QGA) against a traditional Genetic Algorithm (GA) on four
TSPLIB benchmarks (`Burma 14`, `Ulysses 16`, `Bayg 29`, `Att 48`), and contains no formal
theorem/proof environments. This formalization captures every formalizable mathematical component
appearing in the manuscript:

1. Single- and multi-qubit states, quantum gates (`H`, Pauli `X`/`Y`/`Z`, `CNOT`, `Toffoli`,
   `Fredkin`), and multi-qubit chromosome superpositions (§1.1.1, §3.1.1 Eq. (1)–(2)).
2. Quantum rotation matrices `U(θ) ∈ SO(2)`, initialization `U(θ)(H|0⟩)` (Eqs. (3)–(4)), Born-rule
   measurement and deterministic collapse (§3.1.2), amplitude-swap mutation (§3.1.6), revolving-gate
   updates (Eqs. (5)–(6), §3.1.7), and the dynamic angular step-size schedule (§3.2.3).
3. Multi-qubit binary city encoding capacity (§3.1.1), TSP complexity and Hamiltonian-cycle
   reductions (§3.2.1–§3.2.2), cyclic/symmetric tour invariants, duplicate-city repair (§3.1.3),
   order-preserving decimal crossover (§3.1.5), elite selection (§3.1.4), and elitist generation
   monotonicity (§3.1.8).
4. The planar Euclidean TSP non-crossing optimality criterion invoked in §4.4,
   proved via the 2-opt segment-reversal cost identity and strict Euclidean crossing inequality.

Empirical execution timings, fitness curves, and experimental TSPLIB benchmark tables in §4
(Tables 1–4, Figs. 7–22) are experimental measurements rather than mathematical theorems and are
outside formal proof scope.

## Modules & Source Correspondence

All declarations live inside `namespace Papers.arxiv_2409_13788` and are exported via
`Papers/arxiv_2409_13788.lean`.

| Source reference (`arXiv:2409.13788v1`) | Lean module | Key declarations |
| :--- | :--- | :--- |
| §1.1.1, §3.1.1 Eq. (2) | `Defs.lean`, `QuantumGates.lean` | `Qubit`, `hadamardGate_mul_self`, `hadamardGate_ketZero`, `hadamardGate_ketZero_measureProb`, `hadamardGate_ketOne_measureProb`, `pauliXGate_ket`, `pauliYGate_ketZero`, `pauliYGate_ketOne`, `pauliZGate_ketZero`, `pauliZGate_ketOne`, `cnotGate_ket`, `toffoliGate_ket`, `fredkinGate_ket_control_false`, `fredkinGate_ket_control_true`, `fredkinGate_mul_self` |
| §3.1.1 Eq. (1) | `Defs.lean`, `QuantumGates.lean` | `QuantumChromosome`, `QuantumChromosome.card_basis_states`, `QuantumChromosome.sum_sq_norm_toQubits`, `QuantumChromosome.norm_toQubits`, `QuantumChromosome.measure_toQubits_eq_prod` |
| §3.1.1 Eqs. (3)–(4), §3.1.2 | `Defs.lean`, `QuantumGates.lean` | `rotationMatrix_mul`, `rotationMatrix_transpose_mul_self`, `rotationMatrix_det`, `Qubit.init_α`, `Qubit.init_β`, `Qubit.init_probZero`, `Qubit.init_probOne`, `Qubit.init_collapse_bias_on_Ioo`, `eq4_matrix_mul_hadamard_apply_ketZero` |
| §3.1.1 bit width, §3.2.2 | `QuantumGates.lean` | `bitsToNat_lt`, `bitsToNat_bijective`, `floor_log2_not_surjective_of_not_pow_two`, `tsplib_floor_log2_capacities`, `clog2_encoding_minimal` |
| §3.1.6 Quantum mutation | `Defs.lean`, `QuantumGates.lean` | `Qubit.swap`, `Qubit.swap_swap`, `Qubit.toQubits1_swap`, `Qubit.probZero_swap`, `Qubit.probOne_swap`, `Qubit.collapse_swap_of_ne`, `QuantumChromosome.mutateAt_mutateAt` |
| §3.1.7 Eqs. (5)–(6), §3.2.3 | `Defs.lean`, `QuantumGates.lean` | `Qubit.rotate_zero`, `Qubit.rotate_add`, `Qubit.toQubits1_rotate`, `Qubit.rotate_pos_probOne_lt`, `Qubit.rotate_neg_probZero_lt`, `Qubit.rotate_second_quadrant_counterexample`, `dynamicStepSize_pos`, `dynamicStepSize_strictAnti`, `dynamicStepSize_tendsto_zero`, `dynamicStepSize_att48_endpoints` |
| §3.2.1–§3.2.2 TSP & NP-hardness | `EvolutionaryTSP.lean` | `tsp_reduces_from_hamCycle`, `tsp_npHard`, `tsp_npComplete`, `symTSP_reduces_from_hamCycle`, `symTSP_npHard`, `symTSP_npComplete`, `tourCost_nat_eq_cycleCost`, `tourCost_rotate`, `tourCost_reverse_of_symm`, `exists_optimalTour` |
| §3.1.3 Duplicate-city repair | `Defs.lean`, `EvolutionaryTSP.lean` | `repairTour`, `repairTour_preserves_first_valid`, `repairTour_idempotent`, `repairTour_missing_placed_at_bad` |
| §3.1.5 Decimal crossover | `Defs.lean`, `EvolutionaryTSP.lean` | `orderCrossover`, `orderCrossover_preserves_segment`, `orderCrossover_idempotent_self`, `orderCrossover_nodup` |
| §3.1.4 Elite selection, §3.1.8 | `Defs.lean`, `EvolutionaryTSP.lean` | `eliteReplace_length`, `eliteReplace_sum_le`, `eliteReplace_best_eq`, `bestTourAt_antitone`, `optimalTour_le_bestTourAt`, `bestTourAt_eq_optimal_once_found` |
| §4.4 Non-crossing optimal TSP tours | `EuclideanTSP.lean` | `euclidDist`, `SegmentsProperlyCross`, `crossing_segments_strict_ineq`, `twoOptSwap_tourCost_identity`, `twoOptSwap_tourCost_lt_of_crossing`, `optimalTour_no_crossing`, `unitSquare_crossing_witness` |

## Upstream Reuse

The formalization builds directly on canonical upstream carriers and results from `CslibFrontier`
and `Mathlib`:

- `CslibFrontier.Computability.Circuit.Quantum.Basic`: `Cslib.Quantum.Qubits`,
  `Cslib.Quantum.Gate`, `Cslib.Quantum.unitaryEquiv`, `Cslib.Quantum.Gate.hadamard`,
  `Cslib.Quantum.Gate.hadamard_mul_self`, `Cslib.Quantum.Gate.not`, `Cslib.Quantum.Gate.cnot`,
  `Cslib.Quantum.Gate.toffoli`, `Cslib.Quantum.Gate.ofInvolutive`.
- `CslibFrontier.Foundations.Quantum.Measurement` & `Pauli`: `Cslib.Quantum.ket`,
  `Cslib.Quantum.measure`, `Cslib.Quantum.measureProb`, `Cslib.Quantum.pauliZ`.
- `CslibFrontier.Algorithms.Lean.TSP.Walk`: `Cslib.Algorithms.Lean.TSP.cycleCost`.
- `CslibFrontier.Computability.Complexity.Problems.TSP` & `TSP.Symmetric`:
  `Cslib.Complexity.polyTimeReducible_HamCycle_TSP`, `Cslib.Complexity.TSP_npHard`,
  `Cslib.Complexity.TSP_npComplete`, `Cslib.Complexity.polyTimeReducible_HamCycle_SymTSP`,
  `Cslib.Complexity.SymTSP_npHard`, `Cslib.Complexity.SymTSP_npComplete`.
- `Mathlib`: `EuclideanSpace ℝ (Fin 2)`, `openSegment`, `Collinear`, `Equiv.Perm`, `PMF`,
  `Matrix.det`, `Nat.log`, `Nat.clog`.

## Formalization Notes

Three mathematical details in the source preprint (`arXiv:2409.13788v1`) required clarification or
formal refinement:

1. **Multi-qubit city bit width (§3.1.1)**: The text states that the number of
   qubits per city gene is `n = log₂ N` rounded down (`Nat.log 2 N`). Whenever `N > 0` is not a
   power of `2`, `2 ^ Nat.log 2 N < N`, so an `n`-qubit binary gene cannot surject onto `Fin N`
   (`Papers.arxiv_2409_13788.floor_log2_not_surjective_of_not_pow_two`). In particular, for
   three of the paper's four TSPLIB benchmarks (`tsplib_floor_log2_capacities`), `2 ^ Nat.log 2 14
   = 8 < 14` (`Burma 14`), `2 ^ Nat.log 2 29 = 16 < 29` (`Bayg 29`), and `2 ^ Nat.log 2 48 = 32 <
   48` (`Att 48`), whereas `Ulysses 16` satisfies `2 ^ Nat.log 2 16 = 16`. Rounding up via
   `n = Nat.clog 2 N` is the unique minimal bit width permitting an injective binary encoding of
   all `N` cities (`Papers.arxiv_2409_13788.clog2_encoding_minimal`).
2. **Initialization Eq. (4) notation and collapse bias (§3.1.1 Eq. (4) and §3.1.2)**:
   The printed RHS of Eq. (4) multiplies the `2 × 2` rotation matrix `U(θ)` by
   the `2 × 2` Hadamard matrix `H` without multiplying by `|0⟩ = (1, 0)ᵀ`. Applying `(U(θ) H)` to
   `|0⟩` recovers `Qubit.init θ = U(θ)(H|0⟩)`, whereas the unapplied matrix product has nonzero
   second column (`Papers.arxiv_2409_13788.eq4_matrix_mul_hadamard_apply_ketZero`). Moreover,
   for every `θ ∈ (0, π / 2)` (§3.1.1), `Qubit.init_probZero` and `Qubit.init_probOne` yield
   `α² = (1 - sin(2θ)) / 2 < 1/2 < (1 + sin(2θ)) / 2 = β²`, so the deterministic comparison of
   `α²` against `β²` always collapses initialized qubits to `|1⟩`
   (`Papers.arxiv_2409_13788.Qubit.init_collapse_bias_on_Ioo`).
3. **Revolving-gate sign outside the first quadrant (§3.1.7)**: The prose rule
   rotating positively when `(sample = 1, current = 0)` and negatively when `(sample = 0, current
   = 1)` monotonically increases the target state's probability in the first quadrant
   (`Qubit.rotate_pos_probOne_lt`, `Qubit.rotate_neg_probZero_lt`). Outside the first quadrant
   (where `α · β < 0`), the sign must be negated (`quadrantDirection`); for `q = (-1/√2, 1/√2)`
   and `Δθ = π / 8`, rotating by `+Δθ` strictly decreases `β²`, whereas `-Δθ` strictly increases
   `β²` (`Papers.arxiv_2409_13788.Qubit.rotate_second_quadrant_counterexample`).
