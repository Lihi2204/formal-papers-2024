# Massively Parallel Maximum Coverage Revisited (`arXiv:2411.11277`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Massively Parallel Maximum Coverage Revisited* by Thai Bui and Hoa T. Vu (`arXiv:2411.11277`). All compiled definitions, protocols, lemmas, theorems, remarks, and two counterexamples with sharp repairs (see [Formalization Notes](#formalization-notes)) are proved in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Massively Parallel Maximum Coverage Revisited*
- **Author(s)**: Thai Bui, Hoa T. Vu
- **Copyright**: Copyright © 2024 Thai Bui, Hoa T. Vu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.11277 (`arXiv:2411.11277v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization models the synchronous bitstring Massively Parallel Computation (MPC) model explicitly (`MPCRound`, `MPCProtocol`, `WithinStrictBandwidth` bounding local memory, total bits sent, and total bits received per machine per round) and constructs end-to-end executable bitstring MPC protocols for every algorithm in the paper:

- **Main Theorem (Theorem 1, `main.tex:123-125`)**: A randomized `(1 - 1/e - ε)`-approximation in `O((1/(c_k³ ε³)) · log m · (log(1/(c_k ε)) + log m))` rounds (`n`-independent round bound) and `Õ(n)` strict symmetric per-machine bandwidth when `k ≥ c_k m` and `m ≤ n`, with zero `ε`-dependence in the memory budget.
- **Bounded-Frequency Extension (`main.tex:127, 298-301`)**: When every element belongs to at most `f` sets, drops `k = Ω(m)` and achieves a `(1 - 1/e - ε)`-approximation in `O((f³ / ε⁶) · log²(kf / ε))` rounds (zero `log m` and zero `log n` dependence) and `Õ(n)` strict symmetric bandwidth.
- **Space-Round Tradeoff (`main.tex:129`)**: Using `Õ((1/(c_k ε)) · n)` strict symmetric bandwidth, runs all `O((1/(c_k ε)) log N)` MWU guesses in a single parallel batch to save a `1/(c_k ε)` factor in round complexity.
- **Deterministic Value Approximation (`main.tex:131`)**: Eliminating both universe subsampling and randomized rounding yields a structurally deterministic MPC protocol (`Subsingleton` coin type on every machine in every round) computing a real value in `[(1 - ε) OPT, OPT / (1 - 1/e - ε)]` in `O((1/(c_k³ ε³)) · log(max n m) · log m)` rounds and `Õ(max n m)` strict symmetric bandwidth.

### Upstream Library Reuse

- `CslibFrontier.Algorithms.Lean.Submodular.Greedy` (`Cslib.Algorithms.Lean.Submodular.IsSubmodular`, `submodularGreedy`, `one_sub_exp_neg_one_mul_le_submodularGreedy`, `card_submodularGreedy_le`): bridged to Maximum Coverage via `isSubmodular_coverage` (`BaseDefs.lean`) and simulated bit-for-bit in the MPC model in `MPCGreedy.lean`.
- `Cslib.Probability.PMF` (`pi`, `pi_apply`, `pi_map`, `pi_map_eval`, `pi_sum_ge_le_exp`, `bind_map_prodMk_apply`): used throughout for independent per-machine MPC coin spaces, randomized rounding trials, and McGregor–Vu subsampling Chernoff bounds.

### Module Structure

All declarations live under `namespace Papers.arxiv_2411_11277` and are re-exported by `Papers/arxiv_2411_11277.lean`:

| Module | Contents |
| :--- | :--- |
| `BaseDefs.lean` | Maximum Coverage defs, `isSubmodular_coverage`, LP formulations `Π₀`/`Π₁`, Fact 1 (`fact_equiv_lp`), `lp_rescale`, bitstring codecs |
| `Defs.lean` | Synchronous bitstring MPC model (`MPCRound`, `MPCProtocol`, `WithinStrictBandwidth`), binary-tree broadcast & converge-cast, `frequencyProtocol` |
| `PrefixCoverage.lean` | Algorithm 1 (`prefixUnionDetSteps`), Lemma 2 (`lem_prefix_coverage`), Lemma 3 (`lemma_fraction_of_a_collection_combinatorial`, `lemma_fraction_of_a_collection_mpc`), `optCoverage_mul_le` |
| `Oracle.lean` | Dyadic-truncated MPC feasibility oracle (`oracleEval`, `oracleProtocol`), Lemma 4 (`lem_oracle`) |
| `MWU.lean` | Algorithm 2 (`MWUState`, `mwuIter`, `mwuOutput`, `mwuT`), Lemma 6 (`lem_mwu_correctness`) |
| `ParMPC.lean` | Parallel slot/sparse-tagging MPC combinator (`parRound`, `parSteps`, `parSteps_spec_pure`) |
| `MWUMPC.lean` | Constructive bitstring MPC implementation of Algorithm 2 (`mwuProtocol`), Lemma 5 (`lem_mwu_mpc`) |
| `MWUCounterexample.lean` | Concrete finite counterexample (`mwu_infeasible_not_always_detected`) for Lemma 6 (`main.tex:455`) |
| `MWUSolver.lean` | Batched & wide-memory MPC LP solvers (`lpSolverProtocol`, `lpSolverWideProtocol`), Theorem 2 (`thm_solving_mkc_lp`, `thm_solving_mkc_lp_wide_memory`) |
| `Rounding.lean` | Lemma 1 Part 1 (`lem_rounding_expectation`, `lem_rounding_exp_mpc`), `exists_coverage_ge_of_lp`, counterexamples (`rounding_unbounded_opt_counterexample`, `rounding_unbounded_opt_failure_ge_half`), discretization |
| `RoundingMPC.lean` | Batched parallel-OR MPC rounding protocol (`roundingHPProtocol`), sharp repaired Lemma 1 Part 2 (`lem_rounding_hp`) |
| `Subsampling.lean` | Dynamic tag dispatch (`dispatchSteps`), McGregor–Vu subsampling (`subsample_preserves_approx`, `subsampleSteps_spec`), bounded-frequency top-set preservation (`bounded_freq_top_sets_opt`) |
| `MPCGreedy.lean` | Deterministic MPC simulation of `Cslib.Algorithms.Lean.Submodular.submodularGreedy` (`mpcGreedyProtocol`, `mpcGreedyProtocol_spec`, `mpcGreedyProtocol_det`) |
| `MPCCombinators.lean` | Round padding (`padSteps`), dynamic subset embedding (`embedOnSubsetSteps`), frequency broadcast (`computeFreqSteps`), masked pruning (`pruneMaskedSteps`), `lpNumBatches_le_uniform` |
| `MainPipeline.lean` | Fixed-universe end-to-end solver (`fixedUniverseSteps`, `fixedUniverseSteps_spec`) |
| `MainTheorem.lean` | Theorem 1 (`thm_main`) and space-round tradeoff (`thm_main_space_tradeoff`) |
| `BoundedFrequency.lean` | Zero-`log m` top-set broadcast (`fastSelectTopOnSubsetSteps`) and bounded-frequency theorem (`thm_bounded_frequency`) |
| `DetValueApprox.lean` | Structurally deterministic value approximation (`detValueApproxProtocol`, `detValueApproxProtocol_det`, `thm_deterministic_value_approx`) |
| `MainWitnesses.lean` | Unconditional overlapping joint-hypothesis witnesses (`witnessFamily`, `witness_thm_main`, etc.) |

## Main Results

| Source item (`arXiv:2411.11277`, `main.tex`) | Lean 4 declaration(s) in `Papers.arxiv_2411_11277` |
| :--- | :--- |
| Theorem 1 (`main.tex:123-125`) | `mainProtocol`, `mainRounds`, `mainBandwidth`, `thm_main` |
| Bounded-frequency extension (`main.tex:127, 298-301`) | `boundedFreqProtocol`, `boundedFreqRounds`, `boundedFreqBandwidth`, `thm_bounded_frequency` |
| Space-round tradeoff remark (`main.tex:129`) | `mainWideProtocol`, `mainWideRounds`, `mainWideBandwidth`, `thm_main_space_tradeoff` |
| Deterministic value approximation (`main.tex:131`) | `detValueApproxProtocol`, `detValueApproxProtocol_det`, `detValueApproxRounds`, `detValueApproxBandwidth`, `thm_deterministic_value_approx` |
| Preliminaries: frequency broadcast & greedy fallback (`main.tex:138-140`) | `frequencyProtocol`, `frequencyProtocol_spec`, `mpcGreedyProtocol`, `mpcGreedyProtocol_spec` |
| Fact 1 (`main.tex:170-177`) | `fact_equiv_lp`, `pi0_iff_pi1` |
| Theorem 2 (`main.tex:186-198, 325-327`) | `lpSolverProtocol`, `thm_solving_mkc_lp`, `lpSolverWideProtocol`, `thm_solving_mkc_lp_wide_memory` |
| LP rescaling (`main.tex:200-211`) | `lp_rescale` |
| Lemma 1 Part 1 (`main.tex:216-225`) | `lem_rounding_expectation`, `lem_rounding_exp_mpc`, `exists_coverage_ge_of_lp` |
| Lemma 1 Part 2 (`main.tex:224-225, 534-538`) | `rounding_unbounded_opt_counterexample`, `rounding_unbounded_opt_failure_ge_half`, `roundingHPProtocol`, `lem_rounding_hp` (repaired; see Formalization Notes) |
| Algorithm 1 & Lemma 2 (`main.tex:229-269`) | `prefixCoverageProtocol`, `lem_prefix_coverage` |
| Lemma 3 (`main.tex:271-286`) | `lemma_fraction_of_a_collection_combinatorial`, `pruneCollectionProtocol`, `lemma_fraction_of_a_collection_mpc` |
| Universe subsampling (`main.tex:290-297`) | `subsample_preserves_approx`, `approx_of_subsample_good`, `subsampleSteps_spec` |
| Lemma 4 (`main.tex:375-377`) | `oracleEval`, `oracleProtocol`, `lem_oracle` |
| Algorithm 2 & Lemma 5 (`main.tex:389-423`) | `mwuProtocol`, `lem_mwu_mpc` |
| Lemma 6 (`main.tex:450-456`) | `lem_mwu_correctness`, `mwu_infeasible_not_always_detected` (see Formalization Notes) |

## Formalization Notes

During formalization of `arXiv:2411.11277`, two statements in `main.tex` required minor technical clarifications backed by concrete counterexamples; neither affects the validity of Theorem 1, Theorem 2, or any downstream result:

1. **Infeasibility converse in Lemma 6 (`main.tex:450-456`, `arXiv:2411.11277`)**: Lemma 6 states that if the LP `Π₁` is feasible for guess `L`, Algorithm 2 returns a `(1 + ε)`-approximate solution, and writes *"Otherwise, the algorithm correctly concludes that the system is infeasible"* (`main.tex:455`). As proved in the paper's own analysis (`main.tex:458-497`), the multiplicative weights framework actually establishes the contrapositive: whenever a feasible solution exists, Algorithm 2 returns a `(1 + ε)`-approximate solution; whenever it returns a solution, that solution is `(1 + ε)`-approximate; and whenever it reports infeasibility, the LP is indeed infeasible. On an infeasible guess `L` that is nevertheless `(1 + ε)`-approximately feasible, Algorithm 2 can return `some (x, z)` rather than declaring infeasibility.
   - **Witness (`MWUCounterexample.lean`)**: `Papers.arxiv_2411_11277.mwu_infeasible_not_always_detected` constructs an explicit finite instance `mwuCounterexampleFamily : Fin 101 → Finset (Fin 199)` (`n = 199`, `m = 101`, `k = 1`, `L = 100`, `ε = 1/4`, satisfying `AllCovered`, `m ≤ N`, `1/ε < N/10`, and `ε ≤ 1/4`) for which `Π₁` has no exact feasible solution of value `L = 100`, yet `mwuOutput` returns `some (x, z)`.
   - **Sharp statement (`MWU.lean`)**: `Papers.arxiv_2411_11277.lem_mwu_correctness` proves the exact three-part guarantee (feasibility implies `isSome = true`, `some` implies `ConvexRegionP ∧ ApproxPi1`, and `none` implies infeasibility), which suffices cleanly for Theorem 2 (`thm_solving_mkc_lp`), Theorem 1 (`thm_main`), and all downstream theorems.

2. **Upper-bound condition in the high-probability clause of Lemma 1 (`main.tex:216-225, 534-538`, `arXiv:2411.11277`)**: Lemma 1 Part 2 states that `O((1/ε) log m)` independent rounding trials yield a sub-collection covering at least `(1 - 1/e - O(ε)) L` elements with high probability `1 - 1 / poly(m)`, assuming only `∑ x_i ≥ L`, `x_i ≤ ∑_{S_j ∋ i} y_j`, `∑ y_j = k`, and `(x, y) ∈ [0, 1]^n × [0, 1]^m`. In the proof (`main.tex:535`), Markov's inequality is applied to the number of uncovered elements relative to `L`, which requires a nonnegative upper bound `optCoverage S r ≤ C₀ * L` (automatically satisfied in the paper's application to the rescaled LP solution where `L ≥ (1 - O(ε)) OPT_k` and `OPT_r ≤ (r / k) OPT_k ≤ 4 L`). Without such a bound on `optCoverage S r / L`, a single trial can cover `n ≫ L` elements with probability `1/n` and `0` elements otherwise.
   - **Witnesses (`Rounding.lean`)**: `Papers.arxiv_2411_11277.rounding_unbounded_opt_counterexample` and `Papers.arxiv_2411_11277.rounding_unbounded_opt_failure_ge_half` exhibit a valid instance (`m = 2`, `r = 1`, `L = 1`, `n = 2R + 2`, `S_0 = [n]`, `S_1 = ∅`, `y = (1/n, 1 - 1/n)`, `x_i = 1/n`) satisfying all four literal hypotheses of Lemma 1 where `R` independent trials cover `0` elements with exact probability `(1 - 1/n)^R ≥ 1/2`.
   - **Sharp repair (`RoundingMPC.lean`)**: `Papers.arxiv_2411_11277.lem_rounding_hp` adds the hypothesis `(optCoverage S r : ℝ) ≤ C₀ * L` (for any `C₀ > 0`, instantiated with `C₀ = 4` in `MainPipeline.lean`) and proves the full `O((C₀ / ε) log m)`-round MPC high-probability rounding protocol (`roundingHPProtocol`), powering `thm_main`, `thm_main_space_tradeoff`, and `thm_bounded_frequency`.
