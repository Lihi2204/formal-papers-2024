# Simple and Nearly-Optimal Sampling for Rank-1 Tensor Completion via Gauss-Jordan

Formalization in Lean 4 of Alejandro Gomez-Leos and Oscar López, *Simple and Nearly-Optimal Sampling for Rank-1 Tensor Completion via Gauss-Jordan* (`arXiv:2408.05431v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement and proof-step discrepancies found while formalizing Alejandro Gomez-Leos and Oscar López, *Simple and Nearly-Optimal Sampling for Rank-1 Tensor Completion via Gauss-Jordan* (`arXiv:2408.05431v1`, `rank1tc-aug19.tex`). Every entry below is backed by a compiling Lean 4 counterexample and a repaired proof under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Omitted `d ≥ 2` hypothesis in `lemma:parallel_ccp`, `claim:markovchain`, `lemma:rowcollector`, `theorem:main-result`, and `theorem:main-informal`

- **Compiled source location (`arXiv:2408.05431v1`)**: `rank1tc-aug19.tex`, `theorem:main-informal` (lines 204–208), `theorem:main-result` (lines 267–273), `lemma:rowcollector` (lines 442–449), `claim:markovchain` (lines 593–596), and `lemma:parallel_ccp` (lines 746–753).
- **Note**:
  - `lemma:parallel_ccp` explicitly assumes `N ∈ ℕ_{>0}`, `d ∈ ℕ_{>0}`, and `dN ≥ n₀` (unlike `claim:martinagle` in Appendix A, line 814, which specifies `d ≥ 2`). At `d = 1`, for any `n₀ : ℕ` and `C > 0`, choosing `N ≥ n₀` large enough that `1 < C · 1 · log(1 · N)` permits `m = 1` draw; however, each urn contains only one ball, so a single draw deterministically collects every ball and leaves `0` probability (not `≥ 2/3`) of missing a ball.
  - Likewise, in the upper bounds of `lemma:rowcollector`, `claim:markovchain`, `theorem:main-result`, and `theorem:main-informal`, `d = 1` gives `(1 · N)^2 · log 1 = 0` (and `1^2 · log 1 = 0`), forcing `m = 0` samples. With `0` observed entries, `dim span = 0 < 1 = rank_{F₂}(A)`, and no randomized estimator `(R, ν, est)` can simultaneously recover both `U₁ ≡ 1` and `U₂ ≡ 2` (each rank-1 with nonzero entries and `‖U‖_∞ ≤ 2`) with probability at least `2/3`.
- **Lean counterexamples**:
  - [`Papers.arxiv_2408_05431.erratum_parallel_ccp_d_one_counterexample`](Papers/arxiv_2408_05431/LowerBound.lean)
  - [`Papers.arxiv_2408_05431.erratum_upper_bound_d_one_counterexample`](Papers/arxiv_2408_05431/Algorithm.lean)
- **Amended formalization**: `Papers.arxiv_2408_05431.lemma_parallel_ccp`, `Papers.arxiv_2408_05431.claim_markovchain`, `Papers.arxiv_2408_05431.lemma_rowcollector`, `Papers.arxiv_2408_05431.main_result`, and `Papers.arxiv_2408_05431.main_informal` include the hypothesis `2 ≤ d` and are proved under standard Lean axioms.

---

### 2. Path-counting estimate `(e)` in the proof of `claim:markovchain`

- **Compiled source location (`arXiv:2408.05431v1`)**: `rank1tc-aug19.tex`, proof of `claim:markovchain`, step `(e)` (lines 625–632).
- **Note**: Line 625 sums over all length-`m` vertex trajectories `(v₁, ..., v_m) ∈ Paths(G)` never reaching `v*`, and step `(e)` bounds the number of such trajectories by `d^{N · rank_{F₂}(A)}` on the grounds that each loopless compressed walk `(ṽ₁, ..., ṽ_{m̃})` of length `m̃ ≤ rank_{F₂}(A)` arises from at most `d^{N · m̃}` sequences. That argument bounds the number of distinct compressed loopless walks, not the number of distinct length-`m` trajectories `(v₁, ..., v_m)`, since multiple length-`m` vertex trajectories share the same loopless compression while placing self-loops at different time indices `t`. At `d = 3, N = 1, m = 6`, `rank_{F₂}(A) = 3` gives `d^{N · rank_{F₂}(A)} = 27`, whereas there are at least `33` distinct `v*`-avoiding length-`6` vertex trajectories in `G` (`3` constant trajectories plus `30` single-jump trajectories).
- **Lean counterexample**:
  - [`Papers.arxiv_2408_05431.erratum_markovchain_path_counting_counterexample`](Papers/arxiv_2408_05431/RowCollector.lean)
- **Amended proof**: The statement of `claim:markovchain` itself remains valid for all `1 ≤ N` and `2 ≤ d`. `Papers.arxiv_2408_05431.claim_markovchain` proves it directly using an inductive exponential potential `rowPotential` and Markov's inequality without path enumeration.

---

### 3. Decay exponent in `(1 - 1/d)^t ≳ e^{-t/d} ≥ (dN)^{-β}` in the proof of `lemma:parallel_ccp`

- **Compiled source location (`arXiv:2408.05431v1`)**: `rank1tc-aug19.tex`, Appendix A, proof of `lemma:parallel_ccp` (lines 849–866).
- **Note**: Under `t ≤ β d log(dN)` (line 849), line 851 asserts `(1 - 1/d)^t ≳ e^{-t/d} ≥ (dN)^{-β}`, and lines 864–866 plug in `β = 1/4` and `dN ≥ 78` to obtain `exp(-√(dN) / 8) ≤ 1/3` with unit constant. Since `1 - 1/d < e^{-1/d}` for `d ≥ 2` (and at `d = 2`, `(1/2)^t = e^{-t log 2}` decays asymptotically faster than `e^{-t/2}` as `t` grows with `log(dN)`), `(1 - 1/d)^t < (dN)^{-β}` can hold. Concretely, at `d = 2, N = 39` (`dN = 78`), `t = 2`, and `β = 1/4`, we have `2 ≤ (1/4) · 2 · log(2 · 39)` while `(1 - 1/2)^2 = 1/4 < (2 · 39)^{-1/4}`.
- **Lean counterexample**:
  - [`Papers.arxiv_2408_05431.erratum_lower_bound_step_d_two_counterexample`](Papers/arxiv_2408_05431/LowerBound.lean)
- **Amended proof**: `Papers.arxiv_2408_05431.lemma_parallel_ccp` establishes the exact quantitative constants `n₀ = 78` and `C = 1 / 8` using the valid lower bound `1 - 1/d ≥ exp(-2/d)` for `d ≥ 2`, which yields `(1 - 1/d)^{2t} ≥ (dN)^{-1/2}` whenever `m < (1/8) d log(dN)`.

---

### 4. Missing exponent on `ρ` in the squared Frobenius inequality

- **Compiled source location (`arXiv:2408.05431v1`)**: `rank1tc-aug19.tex`, proof of the lower bound of `theorem:main-result` (line 780).
- **Note**: Line 780 writes `‖Û - U‖_F^2 ≥ ρ d^{N-1}` before taking square roots to conclude `‖Û - U‖_F ≥ ρ √(d^{N-1})`. Summing squared coordinate errors `|Û_{i'} - U_{i'}|^2 ≥ ρ^2` over `d^{N-1}` coordinates instead yields `‖Û - U‖_F^2 ≥ ρ^2 d^{N-1}` (omitting the square on `ρ`). Whenever `0 < ρ < 1`, `ρ^2 d^{N-1} < ρ d^{N-1}`; concretely, for `ρ = 1/4, d = 2, N = 2`, `U ≡ 1/4`, and `Û = 0`, we have `‖Û - U‖_F^2 = 1/4 < 1/2 = ρ d^{N-1}`.
- **Lean counterexample**:
  - [`Papers.arxiv_2408_05431.erratum_lower_bound_frob_sq_counterexample`](Papers/arxiv_2408_05431/LowerBound.lean)
- **Amended proof**: `Papers.arxiv_2408_05431.lower_bound_distributional` and `Papers.arxiv_2408_05431.lower_bound_minimax` prove the dimensionally consistent bound `ρ^2 d^{N-1}` on `‖Û - U‖_F^2` and deduce the stated headline bound `‖Û - U‖_F ≥ ρ √(d^{N-1})`.

## Source & Attribution

- **Title**: *Simple and Nearly-Optimal Sampling for Rank-1 Tensor Completion via Gauss-Jordan*
- **Author(s)**: Alejandro Gomez-Leos, Oscar López
- **Copyright**: Copyright © 2024 Alejandro Gomez-Leos, Oscar López (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.05431 (`arXiv:2408.05431v1`); arXiv cs.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every definition, observation, claim, lemma, corollary, algorithm, and theorem of `arXiv:2408.05431v1` (`rank1tc-aug19.tex`, lines 1–906), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Domain repair (`2 ≤ d`)**: The upper sample-complexity bounds (`m ≲ (dN)^2 log d` in `lemma:rowcollector`, `theorem:main-result`, and `theorem:main-informal`) and the parallel coupon-collector lower bound (`lemma:parallel_ccp`) require `2 ≤ d` (see `## Formalization Notes`). When `d = 1`, `log d = 0` forces `m = 0`, and a single draw from `1`-element urns deterministically leaves zero unseen balls; the formalized theorems make `2 ≤ d` explicit and include compiling counterexamples for `d = 1`.
- **Upper-bound generality**: As noted in the proof of exact recovery (`claim_correctness`), `gaussJordanSolver` reconstructs every rank-1 tensor with nonzero entries without requiring a boundedness assumption `‖U‖_∞ ≤ ρ` in the upper-bound clause.
- **Computable linear solver and explicit operation count**: `linearSolve` implements Gauss-Jordan elimination over any `[Field F] [DecidableEq F]` via `TauCeti.rowReduce` and `TauCeti.kernelVector`. `gaussJordanOps` explicitly counts elimination comparisons/row-operations (`rowReduceSolveOps`) on both systems (`ZMod 2` and `ℝ`) plus `2N + 3` operations per query, yielding the concrete constant bound `46 * (qN + m(dN)^2)`.
- **Lower bound**: Both the distributional bound over random Rademacher sign tensors (`signMeasure`) and the minimax Frobenius-norm lower bound (`lower_bound_minimax`) are proved against arbitrary measurable randomized estimators `(R, ν, est)` with explicit constants `n₀ = 78` and `C = 1 / 8`.

## Module Structure & Source Mapping

| Source section & label (`arXiv:2408.05431v1`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Sec. 1: `defn:incoherent-subspace`, `defn:CP`, `defn:incoherent-tensor` | [Basic.lean](Papers/arxiv_2408_05431/Basic.lean) | `IsIncoherentSubspace`, `cpRank`, `IsIncoherentTensor`, `isIncoherentTensor_of_rankOne_unit` |
| Sec. 2: `observation:decomposition_lemma`, `observation:isometry` | [Basic.lean](Papers/arxiv_2408_05431/Basic.lean) | `IsRankOne`, `HasNonzeroEntries`, `signBit`, `bitSign`, `logAbs`, `coeffMatrix`, `observation_decomposition_lemma`, `observation_isometry` |
| Sec. 2–3 & App. B: `lemma:rankA`, `fact:r-gf2-rank`, `claim:samerowspace`, `claim:phi-rowrank`, `corollary:helper` | [Basic.lean](Papers/arxiv_2408_05431/Basic.lean) | `phiMatrix`, `claim_samerowspace`, `claim_phi_rowrank`, `corollary_helper`, `lemma_rankA`, `fact_r_gf2_rank` |
| Sec. 5: `lemma:partial_sys_consistency` | [Basic.lean](Papers/arxiv_2408_05431/Basic.lean) | `lemma_partial_sys_consistency` |
| Sec. 4: `claim:maximal-subset`, `claim:markovchain`, `lemma:rowcollector` | [RowCollector.lean](Papers/arxiv_2408_05431/RowCollector.lean) | `rowSampleMeasure`, `sampledRowSet`, `cumulativeRowSpan`, `rowCollectorSamples`, `claim_maximal_subset`, `claim_markovchain`, `lemma_rowcollector` |
| Sec. 4 proof check | [RowCollector.lean](Papers/arxiv_2408_05431/RowCollector.lean) | `erratum_markovchain_path_counting_counterexample` |
| App. A & Sec. 6: `claim:martinagle`, `lemma:parallel_ccp` | [LowerBound.lean](Papers/arxiv_2408_05431/LowerBound.lean) | `unseenBalls`, `singleUnseen`, `totalUnseen`, `claim_martinagle`, `lemma_parallel_ccp` |
| Sec. 6: `theorem:main-result` (lower bound) | [LowerBound.lean](Papers/arxiv_2408_05431/LowerBound.lean) | `signTensor`, `signMeasure`, `lower_bound_distributional`, `lower_bound_minimax` |
| Sec. 6 & App. A proof checks | [LowerBound.lean](Papers/arxiv_2408_05431/LowerBound.lean) | `erratum_parallel_ccp_d_one_counterexample`, `erratum_lower_bound_step_d_two_counterexample`, `erratum_lower_bound_frob_sq_counterexample` |
| Sec. 2 & 5: `pdcode:exactrank1tc`, `claim:correctness` | [Algorithm.lean](Papers/arxiv_2408_05431/Algorithm.lean) | `linearSolve`, `mulVec_linearSolve_of_consistent`, `gaussJordanParams`, `queryTensor`, `gaussJordanSolver`, `claim_correctness` |
| Sec. 1 & 5: `theorem:main-result`, `theorem:main-informal` | [Algorithm.lean](Papers/arxiv_2408_05431/Algorithm.lean) | `rowReduceSolveOps`, `gaussJordanOps`, `gaussJordanOps_le`, `main_result`, `main_informal` |
| Non-vacuity witness & `d = 1` check | [Algorithm.lean](Papers/arxiv_2408_05431/Algorithm.lean) | `nonvacuous_witness_rank1_completion`, `erratum_upper_bound_d_one_counterexample` |
| Paper umbrella | [../arxiv-2408.05431.lean](Papers/arxiv_2408_05431/) | Re-exports `Basic`, `RowCollector`, `LowerBound`, `Algorithm` |

## Verification Notes

- **Canonical carriers**: Rank-1 tensors are modeled via `Matrix.outerProd`, Euclidean incoherence via `Submodule.starProjection` on `EuclideanSpace ℝ (Fin d)`, tensor norms via `Matrix.frobeniusNorm`, and uniform sampling via `Measure.pi` over `Measure.uniformOfFinset`.
- **Non-vacuity**: `nonvacuous_witness_rank1_completion` verifies exact Gauss-Jordan reconstruction on the concrete mixed-sign `2 × 2` rank-1 tensor `![1, -2] ⊗ ![3, 4]` from `3 = dN - (N - 1)` observed entries.
- **Discrepancies**: Compiled-source statement and proof-step discrepancies (together with compiling Lean counterexamples and repaired proofs) are documented in `## Formalization Notes`.
