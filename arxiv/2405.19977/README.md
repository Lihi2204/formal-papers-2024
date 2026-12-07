# Consistent Submodular Maximization (`arXiv:2405.19977`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all theoretical results in *Consistent Submodular Maximization* by Paul Dütting, Federico Fusco, Silvio Lattanzi, Ashkan Norouzi-Fard, and Morteza Zadimoghaddam (`arXiv:2405.19977`). All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

## Source & Attribution

- **Title**: *Consistent Submodular Maximization*
- **Author(s)**: Paul Dütting, Federico Fusco, Silvio Lattanzi, Ashkan Norouzi-Fard, Morteza Zadimoghaddam
- **Copyright**: Copyright © 2024 Paul Dütting, Federico Fusco, Silvio Lattanzi, Ashkan Norouzi-Fard, Morteza Zadimoghaddam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.19977 (`arXiv:2405.19977v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2405_19977` and are re-exported by `Papers/arxiv_2405_19977.lean`:

- `Papers/arxiv_2405_19977/Defs.lean`: Cardinality-constrained monotone submodular maximization (`optValue`, `IsFeasibleOn`, `IsOnlineFeasible`, `IsConsistentOn`, `IsStepConsistent`, `IsApproxOn`), marginal set gains (`marginalGainSet`), and submodular averaging lemmas (`sum_marginalGain_erase_le`, `exists_marginalGain_erase_le_div`).
- `Papers/arxiv_2405_19977/LowerBound.lean`: Section 3 deterministic lower bound (`thm:2_deterministic`).
- `Papers/arxiv_2405_19977/EncompassingSet.lean`: Section 4 `Encompassing-Set` algorithm (`alg:window-swapping`), `lem:OPTvsV`, `lem:SvsV`, and `thm:1consistent`.
- `Papers/arxiv_2405_19977/ChasingLocalOpt.lean`: Section 5 `Chasing-Local-Opt` (Algorithm 3, `main.tex:378`), `Min-Swap` (`alg:swap`), local optimality (`def:local`), consistency (`chasing_consistent`), telescoping (`cl:telescopic`), backward-peeling (`cl:local1`), and multiplicative gain (`cl:multiplicative`).
- `Papers/arxiv_2405_19977/ChasingLocalOptApprox.lean`: Section 5 `cl:local2`, `thm:eswapping` (`(φ + 1 + 9ε)`-approximation and `(2.619 + 9ε)` numerical bound), non-vacuity witness, and compiling counterexamples for the two formalization-note items below.
- `Papers/arxiv_2405_19977/SwappingTight.lean`: Appendix B `Swapping` algorithm (Algorithm 4), `1`-consistency, and tight `(4 - ε)` lower bound (`swap:tight`, `ex:swapping`).
- `Papers/arxiv_2405_19977/InstabilityExamples.lean`: Appendix A instability constructions (`ex:covering` for optimal and greedy solutions with small tie-breaking parameter `0 < δ < 1/2`, and `ex:exponential` for exponential marginal dominance).

Empirical evaluation figures in Section 6 (`sec:experiments`) and Appendix C (`app:other_experiments`) are experimental benchmarks without theorem statements and are outside the formalization scope.

## Main Results

| Source reference (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2405_19977` | Summary |
| :--- | :--- | :--- |
| Section 3, Theorem `thm:2_deterministic` (`main.tex:227`) | `no_consistent_lt_two_approx`, `no_consistent_streaming_lt_two_approx` | No deterministic `C`-consistent algorithm achieves a `(2 - ε)`-approximation for any `C : ℕ` and `ε ∈ (0, 1)`. |
| Section 4, Algorithm `alg:window-swapping` (`main.tex:247`) | `encompassingAlg`, `encompassing_feasible`, `encompassing_consistent` | `Encompassing-Set` maintains feasibility and `1`-consistency on every stream. |
| Section 4, Lemma `lem:OPTvsV` (`main.tex:266`) | `encompassing_opt_le_benchmark` | `f(OPT_t) ≤ (1 + β) f(B_t)` at every prefix `t`. |
| Section 4, Lemma `lem:SvsV` (`main.tex:296`) | `encompassing_benchmark_ge_sdiff` | `(1 + β/k)^k f(B_t \ S_t) ≤ f(B_t)` at every prefix `t`. |
| Section 4, Theorem `thm:1consistent` (`main.tex:324`) | `encompassing_approx_exact`, `encompassing_factor_le`, `encompassing_one_consistent_and_approx_explicit`, `encompassing_one_consistent_and_approx`, `encompassing_nonvacuity_witness` | With `β = 1.14`, `Encompassing-Set` is `1`-consistent and achieves a `(3.147 + 10 / k)`-approximation for every `k > 0` (`3.147 + O(1/k)`). |
| Section 5, `Min-Swap` / `Chasing-Local-Opt` (`main.tex:367, 385, 399`) | `minSwap`, `chasingLocalOptAlg`, `IsLocalOptimum`, `chasing_feasible`, `chasing_consistent` | `Chasing-Local-Opt` is feasible and `(⌈(1/ε) log_φ(12/ε)⌉ + 1)`-consistent. |
| Section 5, Claim `cl:telescopic` (`main.tex:428–431`) | `chasing_telescopic`, `counterexample_claim_telescopic_literal` | Repaired `r_ℓ` telescoping bound matching the proof (`main.tex:449`); literal `s_ℓ` display counterexample. |
| Section 5, Claim `cl:local1` (`main.tex:457–460`) | `chasing_local1_exact`, `chasing_local1_of_one_le_eps_mul_k`, `chasing_local1_of_not_localOpt`, `counterexample_claim_local1_literal` | Exact unconditional bound, literal bound under `1 ≤ ε k` or non-local-optimal `S_t`, and counterexample for `ε k < 1` at a local optimum. |
| Section 5, Claim `cl:multiplicative` (`main.tex:480`) | `chasing_multiplicative` | `f(S_t) ≥ (1 + (φ - 1)/k)^L f(S_τ)`. |
| Section 5, Claim `cl:local2` (`main.tex:503`) | `chasing_local2_via_union`, `chasing_local2` | Unconditional `f(OPT_t) - φ f(S_τ) ≤ (1 + 4ε) f(S_t) + ∑ f(r_ℓ \| A_{ℓ-1} \ {r_ℓ})` for all `k > 0`, `ε > 0`. |
| Section 5, Theorem `thm:eswapping` (`main.tex:403`) | `chasing_approx`, `chasing_consistent_and_approx`, `chasing_approx_numerical`, `chasing_nonvacuity_witness` | `Chasing-Local-Opt` is `(⌈(1/ε) log_φ(12/ε)⌉ + 1)`-consistent and `(φ + 1 + 9ε)`-approximate (`≤ 2.619 + 9ε`) for all `k > 0` and `ε ∈ (0, 1)`. |
| Appendix A, Example `ex:covering` (`main.tex:673`) | `coveringEx_unique_opt_even`, `coveringEx_unique_opt_odd`, `coveringEx_greedy_even`, `coveringEx_greedy_odd`, `coveringEx_greedy_full_instability` | For `0 < δ < 1/2`, both the unique optimum and `submodularGreedy` swap all `k` elements on every step `2k ≤ t < 2i`. |
| Appendix A, Example `ex:exponential` (`main.tex:690`) | `expExObj`, `expExObj_range_lt_singleton` | Normalized monotone submodular additive function `f({t}) = 2^t` satisfies `f({0, …, t-1}) < f({t})`. |
| Appendix B, `swap:tight` / `ex:swapping` (`main.tex:695, 719`) | `swappingAlg`, `swapping_consistent`, `swapping_feasible`, `swapping_on_swappingEx_eq`, `swappingEx_ratio_ge`, `swapping_tight` | Algorithm 4 (`Swapping`) is `1`-consistent and attains approximation ratio at least `4 - ε` for every `ε ∈ (0, 1)`. |

## Upstream Reuse

This formalization builds directly on canonical upstream libraries without duplicating definitions:

- `CslibFrontier.Algorithms.Lean.Submodular.Basic`: `IsSubmodular`, `marginalGain`, `modularSum`, `weightedCoverage`, and diminishing-returns lemmas.
- `CslibFrontier.Algorithms.Lean.Submodular.Greedy`: `submodularGreedy`, `submodularGreedyLoop`, `submodularGreedyStep`, and `scanCandidates`.
- `CslibFrontier.Computability.Streaming.Basic`: `Cslib.Streaming.Algorithm` (`state`, `stateFrom`, `run`) used to model `encompassingAlg`, `chasingLocalOptAlg`, and `swappingAlg`, and to instantiate the lower bound in `no_consistent_streaming_lt_two_approx`.
- `Mathlib.NumberTheory.Real.GoldenRatio`: `Real.goldenRatio` (`φ`) and its defining identities.

## Formalization Notes

During formalization of `arXiv:2405.19977`, two minor discrepancies in intermediate claims of Section 5 were identified; both are locally repaired without affecting Theorem `thm:eswapping` (which holds unconditionally for all `k > 0` and `ε ∈ (0, 1)`):

1. **Claim `cl:telescopic` (`main.tex:431`, `arXiv:2405.19977`)**: The displayed statement writes `f(S_t) ≥ f(S_τ) + (φ - 1) ∑_{ℓ=1}^L f(s_ℓ | A_{ℓ-1} \ {r_ℓ})` with `s_ℓ` inside the sum, whereas its own proof (`main.tex:449`) and both downstream applications in Theorem `thm:eswapping` (`main.tex:524`, `main.tex:550`) use the removed element `r_ℓ`: `f(r_ℓ | A_{ℓ-1} \ {r_ℓ})`. The literal `s_ℓ` inequality does not hold in general; `Papers.arxiv_2405_19977.counterexample_claim_telescopic_literal` provides a compiling counterexample on `Fin 2` with `k = 1`, `ε = 1/2`, additive weights `w(0) = 1`, `w(1) = 1.62`, and `stream = [0, 1]`. `Papers.arxiv_2405_19977.chasing_telescopic` proves the intended `r_ℓ` form used throughout the remainder of the proof.
2. **Claim `cl:local1` (`main.tex:460`, `arXiv:2405.19977`)**: The proof step at `main.tex:475` bounds the number of rejected arrivals `|I \ (S_t ∪ A)| ≤ ⌈ε k⌉` by `2 ε k`, which requires `ε k ≥ 1`. When `ε k < 1` and `S_t` is a local optimum, the literal inequality `f(I ∪ A) ≤ (1 + 4ε) f(S_t) + ∑_{ℓ=1}^L f(r_ℓ | A_{ℓ-1} \ {r_ℓ})` fails: `Papers.arxiv_2405_19977.counterexample_claim_local1_literal` constructs a counterexample with `k = 1`, `ε = 1/100`, additive weights `w(0) = 1`, `w(1) = 3/2`, and `stream = [0, 1]`, where `S_1 = S_2 = {0}`, `L = 0`, and `f(I ∪ A) = 5/2 > (1 + 4/100) * 1`. In the formalization, `Papers.arxiv_2405_19977.chasing_local1_exact` establishes the exact backward-peeling inequality unconditionally, `Papers.arxiv_2405_19977.chasing_local1_of_one_le_eps_mul_k` proves the literal bound for `1 ≤ ε k`, and `Papers.arxiv_2405_19977.chasing_local1_of_not_localOpt` shows that the literal bound holds unconditionally for all `k > 0` and `ε ∈ (0, 1)` whenever `S_t` is not a local optimum (handling `ε k < 1` via `t - τ ≤ 1` and the multiplicative progress of at least `chasingExtraSwaps ε` swaps when `S_t` is not locally optimal). Consequently, both Claim `cl:local2` (`Papers.arxiv_2405_19977.chasing_local2`) and Theorem `thm:eswapping` (`Papers.arxiv_2405_19977.chasing_approx`) hold unconditionally for all `k > 0` and `ε ∈ (0, 1)`.
