# An FPRAS for Model Counting for Non-Deterministic Read-Once Branching Programs

Lean 4 (`v4.36.0`) formalization of Kuldeep S. Meel and Alexis de Colnet, *"An FPRAS for Model Counting for Non-Deterministic Read-Once Branching Programs"* (`arXiv:2406.16515`).

## Source & Attribution

- **Title**: *An FPRAS for Model Counting for Non-Deterministic Read-Once Branching Programs*
- **Author(s)**: Kuldeep S. Meel, Alexis de Colnet
- **Copyright**: Copyright © 2025 Kuldeep S. Meel, Alexis de Colnet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.16515 (`arXiv:2406.16515`); arXiv:2406.16515
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package proves the main result of `arXiv:2406.16515` — the existence of a fully polynomial-time randomized approximation scheme (FPRAS) for model counting over non-deterministic free binary decision diagrams (`#nFBDD`) — unconditionally under standard Lean axioms, with zero `sorry`s and zero megatheorem axioms.

Every compiled definition, normalization step, derivation-path lemma, random-process moment bound, and main FPRAS guarantee from `main.tex` is formalized in `namespace Papers.arxiv_2406_16515`. Where the unpartitioned coupling and parameter inequalities in the source preprint (`main.tex:468-493`, `721-725`, `744-748`, `801-803`) do not hold literally, we provide compiling `0`-sorry counterexamples under standard Lean axioms and prove a sharp layer-partitioned repair (`layeredRun`, `approxMCnFBDDLayered`) establishing the full FPRAS theorem (`NBDD.repaired_theorem1_fpras`) for all free `NBDD n`, all `ε > 0`, and all `δ > 0`.

## Upstream Libraries Reused

- `CslibFrontier.Computability.BranchingProgram.Nondeterministic`: semantic equivalence bridge `NBDD.toCslibNBP` and `NBDD.accepts_toCslibNBP_iff` connecting `NBDD` to `Cslib.BranchingPrograms.NBP`.
- `CslibFrontier.Probability.PMF.Coin`: Bernoulli subsampling `reducePMF` built on `Cslib.Probability.PMF.coin`.
- `CslibFrontier.Probability.Product`, `CslibFrontier.Probability.PMF.{Event,Expect,Union}`: finite product distributions `Cslib.Probability.PMF.pi`, marginal/expectation identities, and finite union bounds.
- `CslibFrontier.Probability.Concentration`: finite-PMF Hoeffding inequality `Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul` for both inner median-of-means and outer median amplification.
- `CslibFrontier.Foundations.Data.Finset.Median`: real lower median `Cslib.median` and majority bounds `Cslib.median_le`, `Cslib.le_median` in `approxMCnFBDDLayered`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2406_16515.lean` | Top-level re-export of all 11 submodules. |
| `Papers/arxiv_2406_16515/NFBDD.lean` | `PartialAssign`, `NBDD`, `NormalNFBDD`, `NBDD.toCslibNBP`, layer decomposition, and model-count API. |
| `Papers/arxiv_2406_16515/NormalizeBuilder.lean` | DAG reachability, liveness check (`isLive`), and `RawDAG` normalization steps. |
| `Papers/arxiv_2406_16515/MakeComplete.lean` | **Lemma 1**: `NBDD.makeComplete`, semantic equivalence, and `O(n |B|²)` size/step bounds. |
| `Papers/arxiv_2406_16515/DerivationPath.lean` | **Definitions 1–2** (`derivationPath`, `lcpn`, `divergeSet`) and **Lemma 3**. |
| `Papers/arxiv_2406_16515/PMFUtils.lean` | Finite-support `PMF` helpers, `reducePMF`, exact rational `medianRat`, Markov, and Chebyshev. |
| `Papers/arxiv_2406_16515/RandomProcess.lean` | Fixed-table random process (`rpLayer`, `rpOrHat`) and **Lemmas 5–6**. |
| `Papers/arxiv_2406_16515/Algorithm.lean` | **Lemma 2**, unpartitioned `unpartRun`, repaired `layeredTableLaw` / `layeredRun`, exact layer-independence invariant (`layeredRun_marginal_eq`), and one-step overflow decomposition (`layeredRun_overflow_step_le`). |
| `Papers/arxiv_2406_16515/Counterexamples.lean` | Concrete 1-variable witness `counterexB1` and counterexamples for Lemma 4 Eq. 1 + Fact 1, Lemma 9 expectation step, and Lemma 8 layer/Chebyshev bounds. |
| `Papers/arxiv_2406_16515/CounterexamplesEq2.lean` | Concrete 2-variable witness `counterexB2` and counterexample for Lemma 4 Eq. 2 + Fact 1. |
| `Papers/arxiv_2406_16515/Concentration.lean` | **Claims 1–2**, repaired variance/Chebyshev/Hoeffding median-of-means bounds, and **Repaired Lemmas 8–9**. |
| `Papers/arxiv_2406_16515/MainResult.lean` | **Repaired Lemma 7**, **Repaired Theorem 1** (`approxMCnFBDDLayered` accuracy + polynomial runtime), and concrete 2-variable overlapping-`∨` non-vacuity witness `witness_repaired_theorem1`. |

## Paper-to-Lean Correspondence

All declarations below live inside `namespace Papers.arxiv_2406_16515`.

| Paper Reference (`main.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Section 2 (`159-168`): nBDD, nFBDD, `1`-complete, `0`-reduced, alternating | `PartialAssign`, `NBDD`, `NBDD.IsFree`, `NBDD.IsZeroReduced`, `NBDD.IsAlternating`, `NBDD.IsOneComplete`, `NormalNFBDD`, `NBDD.toCslibNBP` | Faithful |
| **Lemma 1** (`lemma:makeComplete`, `170-181`) | `NBDD.makeComplete`, `NBDD.eval_makeComplete`, `NBDD.modelCount_makeComplete`, `NBDD.size_makeComplete_le`, `NBDD.makeCompleteSteps_le` | Faithful |
| Algorithms 1–5 (`285-357`): `EstimateAndSample`, `Reduce`, `Union`, `ApproxMCnFBDDcore` | `reducePMF`, `NormalNFBDD.unionOp`, `NormalNFBDD.decProb`, `NormalNFBDD.estOrProb`, `NormalNFBDD.unpartRun`, `NormalNFBDD.layeredRun`, `NormalNFBDD.approxMCnFBDDcoreLayered` | Original & repaired |
| Algorithm 6 (`363-375`): `ApproxMCnFBDD` | `NBDD.approxMCnFBDDLayered`, `NBDD.approxMCnFBDDLayeredSteps` | Repaired (see Notes) |
| **Definition 1** (`387-394`): derivation path `path(α, q)` | `DerivPath`, `NormalNFBDD.derivationPath`, `NormalNFBDD.derivationPath_spec`, `NormalNFBDD.derivationPath_injective` | Faithful |
| **Lemma 2** (`398-407`): derivation-path consistency | `NormalNFBDD.DerivationConsistentUpTo`, `NormalNFBDD.algoConsistentWithDerivationPath_unpart`, `NormalNFBDD.algoConsistentWithDerivationPath_layered` | Faithful |
| **Definition 2** (`412-418`): `lcpn` and `I(α, q, ℓ)` | `DerivPath.lcpnIdx`, `DerivPath.lcpn`, `NormalNFBDD.divergeSet` | Faithful |
| **Lemma 3** (`lemma:derivation_path`, `421-426`) | `NormalNFBDD.card_divergeSet_mul_le`, `NormalNFBDD.card_divergeSet_le_div` | Faithful |
| Section 5.2 (`445-464`): random process `𝔖^r_{h,t}(q)`, `𝔖̂^r_h(q)` | `NormalNFBDD.rpInit`, `NormalNFBDD.rpLayer`, `NormalNFBDD.rpOrHat` | Faithful |
| **Lemma 4** (`lemma:not_so_black_magic`, `468-488`) + **Fact 1** (`fact:independence`, `491-493`) | Counterexamples: `not_lemma4_and_fact1_eq1`, `not_lemma4_and_fact1_eq2`; Repair: `NormalNFBDD.layeredRun_marginal_eq` | Repaired (see Notes) |
| **Lemma 5** (`lemma:proba_first_order`, `497-501`) | `NormalNFBDD.prob_mem_rpLayer`, `NormalNFBDD.prob_mem_rpOrHat`, `NormalNFBDD.expect_card_rpLayer`, `NormalNFBDD.expect_card_rpOrHat` | Faithful |
| **Lemma 6** (`lemma:proba_second_order`, `503-512`) | `NormalNFBDD.prob_mem_both_rpLayer_le`, `NormalNFBDD.prob_mem_both_rpOrHat_le`, `NormalNFBDD.prob_mem_cond_rpLayer_le`, `NormalNFBDD.prob_mem_cond_rpOrHat_le` | Faithful |
| **Claim 1** (`594-611`) & decision propagation (`636`) | `NormalNFBDD.claim_bad_event_iff_minimal`, `NormalNFBDD.claim_decision_deltaInterval`, `NormalNFBDD.goodTableUpTo_updateOddTable` | Faithful |
| **Claim 2** (`claim:hat_rho`, `681-686`) | `NormalNFBDD.minChildProb_ge_of_good`, `NormalNFBDD.claim_hat_rho` | Faithful |
| **Lemma 8** (`lemma:proba_p(q)`, `541-543`, `705-759`) | Counterexamples: `not_variance_sum_layer_bound`, `not_chebyshev_bound_paper_ns`, `not_chebyshev_bound_paper_ns_nat`; Repair: `NormalNFBDD.var_card_rpOrHat_le`, `NormalNFBDD.prob_batchMean_not_nablaInterval_le`, `NormalNFBDD.prob_median_not_nablaInterval_le`, `NormalNFBDD.repaired_lemma8` | Repaired (see Notes) |
| **Lemma 9** (`lemma:proba_S(q)`, `545-547`, `780-812`) | Counterexample: `not_lemma9_expectation_step`; Repair: `NormalNFBDD.layeredRun_overflow_step_le`, `NormalNFBDD.repaired_lemma9_good_and_overflow`, `NormalNFBDD.repaired_lemma9` | Repaired (see Notes) |
| **Lemma 7** (`lemma:main_result_core`, `522-527`) | `NormalNFBDD.repaired_lemma7_fail_le`, `NormalNFBDD.repaired_lemma7_accuracy`, `NormalNFBDD.coreLayeredSteps` | Repaired (see Notes) |
| **Theorem 1** (`theorem:main_result`, `140-146`) | `NBDD.repaired_theorem1_accuracy`, `NBDD.repaired_theorem1_runtime`, `NBDD.repaired_theorem1_fpras`, `witness_repaired_theorem1` | Repaired (see Notes) |

## Formalization Notes

During formalization of `arXiv:2406.16515`, we identified four points where the unpartitioned coupling and intermediate numerical bounds in `main.tex` require refinement to close formally. In each case we ship a compiling `0`-sorry counterexample under standard Lean axioms together with a sharp repair that preserves the paper's main FPRAS result (Theorem 1).

1. **Sample-table coupling in Lemma 4 (`main.tex:468-488`) and Fact 1 (`main.tex:491-493`)**:
   In the unpartitioned algorithm (`unpartRun`), the same `n_t · n_s` sample sets `Ŝ^r(q)` used to compute the probability estimate `p(q)` at a `∨`-node `q` are subsequently reduced to form `S^r(q)` and propagated upward to ancestor nodes. Consequently, conditioned on `p(q) = t`, the sample sets `S^r(q)` (and downstream hat sets `Ŝ^r(q')` above `q`) are biased toward the realizations that produced `p(q) = t` and are not distributed like independent copies of the fixed-table random process `𝔖^r_{h,t}(q)` or `𝔖̂^r_h(q)`.
   - **Witnesses**:
     - `Papers.arxiv_2406_16515.not_lemma4_and_fact1_eq1` (`Counterexamples.lean`) constructs the 1-variable `NormalNFBDD 1` `counterexB1` (`|mod(q_source)| = 2`) and proves that for every `n_t ≥ 1` and `n_s ≥ 1`, the joint probability of `(p(q_source) = 1/4 ∧ ∀ r, S^r(q_source) = mod(q_source))` under `unpartRun` equals `(1/16)^(n_t * n_s)`, whereas Lemma 4 Eq. 1 (`main.tex:480-482`) together with Fact 1 (`main.tex:491-493`) predicts `Pr[p(q_source) = 1/4] · (1/16)^(n_t * n_s)` with `Pr[p(q_source) = 1/4] < 1`.
     - `Papers.arxiv_2406_16515.not_lemma4_and_fact1_eq2` (`CounterexamplesEq2.lean`) extends `counterexB1` to the 2-variable `NormalNFBDD 2` `counterexB2` (adding a deterministic layer-3/4 wrapper `x₁ ∧ q₃`) and proves the corresponding strict mismatch for Lemma 4 Eq. 2 (`main.tex:484-486`) + Fact 1 for every `n_t ≥ 1` and `n_s ≥ 1`.
   - **Repair**: Partitioning the initial sample pool into `n` independent groups of `n_t · n_s` states (`NormalNFBDD.layeredRun`) and consuming one fresh group exclusively to estimate each even layer `2k + 2` completely eliminates sample-table reuse. `NormalNFBDD.layeredRun_marginal_eq` establishes the exact layer-independence invariant: forgetting the overflow flag, the joint law of `(h, active groups)` after `k` layer pairs equals drawing `h ~ layeredTableLaw k` and then drawing `rem · n_t · n_s` conditionally independent states from `rpLayer h (2k)`.

2. **Expectation factorization in Lemma 9 (`main.tex:801-803`)**:
   The same reuse of `Ŝ^r(q)` in `S^r(q)` causes the expectation identity `E[|S^r(q)| · 1(p(q) = t, H(q) = h)] = E[|𝔖^r_{h,t}(q)|] · Pr[p(q) = t, H(q) = h]` (`main.tex:801-803`) to fail for the unpartitioned algorithm.
   - **Witness**: `Papers.arxiv_2406_16515.not_lemma9_expectation_step` (`Counterexamples.lean`) proves that on `counterexB1` with `n_t = n_s = 1`, the left-hand side equals `1 / 4` whereas the factorized right-hand side equals `(1 / 2) · (1 / 4) = 1 / 8`.
   - **Repair**: Using `NormalNFBDD.layeredRun_overflow_step_le` together with `layeredRun_marginal_eq`, `NormalNFBDD.repaired_lemma9_good_and_overflow` and `NormalNFBDD.repaired_lemma9` recover the exact `≤ 1 / 8` overflow bound for `θ ≥ 16 n n_t n_s (1 + κ) |B|`.

3. **Layer count and Chebyshev parameter threshold in Lemma 8 (`main.tex:721-725`, `744-748`)**:
   - In the variance calculation (`main.tex:721-725`), a `∨`-node `q` at layer `i ≤ 2n` has `i` preceding layers `j ∈ [0, i - 1]` rather than `n`, so the uniform bound on `∑_{j=0}^{i-1} |mod(q)|` yields `2n μ² / (1 - κ)` rather than `n μ² / (1 - κ)` (`Papers.arxiv_2406_16515.not_variance_sum_layer_bound`).
   - In the Chebyshev step (`main.tex:744-748`), `(1 + κ)² / (1 - κ)` exceeds `1` for every `κ ∈ (0, 1)` (it increases from `1` rather than decreasing), and with `n_s = 4n / κ²` (or `⌈4n / κ²⌉₊`), the Chebyshev upper bound `((1 + κ)² / (κ² n_s)) · (1 / (1 - κ) + n / (1 - κ))` strictly exceeds `1 / 4` (`Papers.arxiv_2406_16515.not_chebyshev_bound_paper_ns` and `not_chebyshev_bound_paper_ns_nat`).
   - **Repair**: `NormalNFBDD.var_card_rpOrHat_le` proves `Var[|𝔖̂_h(q)|] ≤ μ + 2n μ² / (1 - κ)`, and `NormalNFBDD.prob_batchMean_not_nablaInterval_le` establishes the `≤ 1 / 4` single-batch Chebyshev failure bound for the sharp threshold `n_s ≥ 4 (2n + 1) (1 + κ)² / (κ² (1 - κ))`. In `NBDD.approxMCnFBDDLayered`, clamping `ε' = min ε (1 / 2)` keeps `κ' = ε' / (1 + ε') ≤ 1 / 3` and `(1 + κ')² / (1 - κ') ≤ 8 / 3 ≤ 3`, so `n_s = max 1 ⌈12 (2n + 1) / κ'²⌉₊` suffices uniformly for all `ε > 0`.

4. **Polynomial runtime exponents of the repaired FPRAS (`main.tex:142`, `523`, `536`)**:
   Maintaining `n` independent sample groups adds a factor of `n` to both the active state count and `θ` (`n²` overall), and expanding `θ = Θ(n n_t n_s |B'|)` yields `n_t² = O(log²(n |B|))` in place of `log |B|`. `NBDD.repaired_theorem1_runtime` and `NBDD.repaired_theorem1_fpras` prove an explicit unconditional polynomial bound `O((n + 1)^7 (|B| + 1)^6 (1/ε + 3)^4 log²(288 (n + 1) (|B| + 1)²) (max 0 (log(1/δ)) + 1))` together with the `(ε, δ)` accuracy guarantee for every free `NBDD n` (including unsatisfiable instances detected via `B.isLive B.source` and `n = 0`), every `ε > 0`, and every `δ > 0`.
