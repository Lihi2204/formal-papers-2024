# Improved Evolutionary Algorithms for Submodular Maximization with Cost Constraints (`arXiv:2405.05942`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Yanhui Zhu, Samik Basu, and A Pavan,
*"Improved Evolutionary Algorithms for Submodular Maximization with Cost Constraints"*
(`arXiv:2405.05942`, IJCAI 2024, DOI `10.24963/ijcai.2024/783`). All definitions, theorems,
repairs, and counterexamples are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Improved Evolutionary Algorithms for Submodular Maximization with Cost Constraints*
- **Author(s)**: Yanhui Zhu, Samik Basu, A Pavan
- **Copyright**: Copyright © 2024 Yanhui Zhu, Samik Basu, A Pavan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.05942 (`arXiv:2405.05942v2`); DOI: https://doi.org/10.24963/ijcai.2024/783
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2405_05942.lean`: Public umbrella re-exporting all submodules under
  `namespace Papers.arxiv_2405_05942`.
- `Papers/arxiv_2405_05942/Defs.lean`: Problem 1 (`SMCInstance`), surrogate function `g`
  (Definition 1), Chernoff lower tail (Lemma 1), greedy marginal-gain lower bound (Lemma 2),
  Section 5 directed vertex cover objective (`directedVertexCover`), and a concrete non-vacuity
  witness (`smcInstance_nonvacuous_witness`).
- `Papers/arxiv_2405_05942/Probability.lean`: Exponential inequalities, bit-flip mutation PMFs
  (`flipMaskPMF`, `mutatePMF`), adaptive triangular relabeling (`triangularMap`), and sequential
  product tail bounds (`pi_toOuterMeasure_all_le_pow`).
- `Papers/arxiv_2405_05942/EvoPool.lean`: Cardinality-indexed candidate pools (`EvoPool`:
  `F`, `G`, `G'`), single-element maximal marginal-gain augmentation (`bestAugment`), pool update
  (`evoUpdate`), step randomness (`evoStepPMF`), and algebraic density-invariant steps.
- `Papers/arxiv_2405_05942/EvoSMC.lean`: Algorithm 1 (`evo-SMC`, both literal `evoSMC` and
  line-order-repaired `evoSMCFixed`), Definition 2 (`isGoodMutation`, `omegaSeq`, `stateXt`),
  Observation 1 (`goodMutation_prob_ge`), Lemma 4 (`evoSMC_goodMutation_count_tail`), repaired
  Claim 1 (`claim1_repaired`), repaired Lemma 3 (`lemma3_disjunctive_invariant`), and
  **Theorem 1** (`evoSMC_half_approx` for literal Algorithm 1 and `evoSMCFixed_half_approx`).
- `Papers/arxiv_2405_05942/StEvoSMC.lean`: Algorithm 2 (`st-evo-SMC`, both literal
  `stEvoSMCLiteral` and repaired `stEvoSMCWithH`), adaptive decoupling lemma
  (`stEvo_adaptive_miss_eq`, `stEvo_adaptive_miss_le`), repaired Claim 2 (`claim2_repaired`),
  repaired Lemma 6 (`lemma6_repaired`, `lemma6_repaired_of_ge_two`), repaired Lemma 5
  (`lemma5_repaired`), and repaired **Theorem 2** (`stEvoSMC_half_approx_unionBound` and
  `stEvoSMC_half_approx_rescaled`).
- `Papers/arxiv_2405_05942/EvoCounterexamples.lean`: Compiling counterexamples under standard
  Lean axioms for literal Claim 1 (`claim1_literal_counterexample`) and bare Lemma 3
  (`lemma3_bare_counterexample`).
- `Papers/arxiv_2405_05942/StEvoCounterexamples.lean`: Compiling counterexamples under standard
  Lean axioms for literal Claim 2 (`claim2_literal_counterexample`), literal Lemma 6
  (`lemma6_literal_counterexample`), bare Lemma 5 (`lemma5_bare_counterexample`), and literal
  Theorem 2 (`theorem2_literal_n1_counterexample`, `theorem2_ceiling_counterexample`).

## Upstream Libraries Reused

This formalization directly builds on `Mathlib`, `Cslib`, and `CslibFrontier`:

- Submodular set functions (`CslibFrontier.Algorithms.Lean.Submodular.Basic`):
  `Cslib.Algorithms.Lean.Submodular.IsSubmodular`, `marginalGain`, `modularSum`,
  `weightedCoverage`, and their monotonicity/submodularity lemmas.
- Finite-space probability and Chernoff bounds (`CslibFrontier.Probability.Chernoff`,
  `CslibFrontier.Probability.Product`, `CslibFrontier.Probability.PMF.{Coin,Uniform,Event,Map,ToReal}`):
  `Cslib.Probability.PMF.pi_sum_le_one_sub_mul`, `PMF.pi`, `PMF.coin`, `PMF.uniformOfFintype`,
  and outer-measure pushforward/complement identities.
- Real exponential bounds (`CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds`,
  `Mathlib.Analysis.Complex.ExponentialBounds`).

## Paper-to-Lean Correspondence

All formal mathematical definitions, algorithms, observations, claims, lemmas, and theorems in
`main.tex` are formalized below. Section 5 (`main.tex:1092-1183`)
consists of empirical runtime/quality experiments on social and spatial datasets; we formalize its
directed vertex cover objective (`directedVertexCover`) and exclude empirical plots from theorem
scope.

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2405_05942.*`) | Status |
| :--- | :--- | :--- |
| Problem 1 (`pro:smk`, L734-738) | `SMCInstance`, `SMCInstance.IsFeasible`, `SMCInstance.IsOptimal`, `SMCInstance.exists_optimal`, `SMCInstance.maxFeasibleCard` | Faithful (positive element costs `c(e) > 0`) |
| Lemma 1 (`lem:chernoff`, L741-745) | `chernoff_lower_tail` | Faithful (via `Cslib.Probability.PMF.pi_sum_le_one_sub_mul`) |
| Definition 1 (`def:g`, L754-762) | `SMCInstance.surrogate` | Faithful |
| Algorithm 1 (`alg:po`, L769-793) | `EvoPool`, `bestAugment`, `evoUpdate`, `evoStep`, `evoRunPrefix`, `evoSMC`, `evoSMCFixed` | Faithful (`evoSMC` literal; `evoSMCFixed` repaired order) |
| Theorem 1 (`th:po`, L796-800) | `evoSMC_half_approx`, `evoSMCFixed_half_approx`, `evoSMC_support_feasible` | Faithful (holds unconditionally even for literal Algorithm 1) |
| Definition 2 (`def:w`, L805-815) | `bestDensityElem`, `isGoodMutation`, `omegaSeq`, `stateXt` | Faithful |
| Lemma 2 (`lem:greedy`, L822-830) | `SMCInstance.greedy_marginalGain_ge` | Faithful |
| Claim 1 (`claim:lem-assumption`, L927-935) | `claim1_repaired` (counterexample: `claim1_literal_counterexample`) | Repaired (see Formalization Notes) |
| Lemma 3 (`lem:Xt`, L853-857) | `lemma3_disjunctive_invariant` (counterexample: `lemma3_bare_counterexample`) | Repaired (see Formalization Notes) |
| Observation 1 (`obs:probability`, L989-992) | `goodMutation_prob_ge` | Faithful |
| Lemma 4 (`lem:time-po`, L1000-1005) | `evoSMC_goodMutation_count_tail` | Faithful |
| Algorithm 2 (`alg:bpo`, L1022-1054) | `stEvoBlockLen`, `StEvoPool`, `stEvoStepPMF`, `stEvoStep`, `stEvoRunPrefix`, `stEvoSMCLiteral`, `stEvoSMCWithH` | Faithful (`stEvoSMCLiteral` literal; `stEvoSMCWithH` repaired) |
| Claim 2 (`claim:Ft`, L1068-1071) | `claim2_repaired` (counterexample: `claim2_literal_counterexample`) | Repaired (see Formalization Notes) |
| Lemma 5 (`lem:Xt-bpo`, L1073-1080) | `lemma5_repaired` (counterexample: `lemma5_bare_counterexample`) | Repaired (see Formalization Notes) |
| Lemma 6 (unlabeled, L1085-1089) | `lemma6_repaired`, `lemma6_repaired_of_ge_two` (counterexample: `lemma6_literal_counterexample`) | Repaired (see Formalization Notes) |
| Theorem 2 (`th:bpo`, L1060-1063) | `stEvoSMC_half_approx_unionBound`, `stEvoSMC_half_approx_rescaled`, `stEvoSMCWithH_support_feasible` (counterexamples: `theorem2_literal_n1_counterexample`, `theorem2_ceiling_counterexample`) | Repaired (see Formalization Notes) |
| Section 5 objective (L1105-1110) | `directedVertexCover`, `monotone_directedVertexCover`, `isSubmodular_directedVertexCover`, `smcInstance_nonvacuous_witness` | Faithful + non-vacuity witness |

## Formalization Notes

During formalization of `arXiv:2405.05942`, we identified several small statement or pseudocode
discrepancies in `main.tex`. Each item below is accompanied by a
compiling counterexample theorem proved strictly under standard Lean axioms and a corresponding
sharp repaired theorem.

1. **Algorithm 1 update line order and Claim 1 (`claim:lem-assumption`, `main.tex:783-788`, `927-935`)**:
   In the pseudocode of Algorithm 1 (`main.tex:783-788`, and similarly Algorithm 2 `main.tex:1044-1049`),
   the single-element augmentation `Q ← G_i ∪ {v}` is computed from the *previous* `G_i` and stored
   into `G'_i` *before* assigning `G_i ← S'`. When `G_i` transitions from `∅` to a nonempty set
   `S'`, `G'_i` only records an augmentation of `∅` rather than of `S'`, so Claim 1
   (`f(G'_{ω(t)}) ≥ (1/2) f(OPT_β)` whenever `f(X_t ∪ {o*}) ≥ (1/2) f(OPT_β)`) does not hold
   literally under the printed line order.
   - *Counterexample*: `Papers.arxiv_2405_05942.claim1_literal_counterexample` constructs a
     4-element weighted coverage instance where `ω(2) = 1`, `X_2 = G_1 = {0}`,
     `c(X_2) = 42 < 50 = c(OPT_β) - c(o*)`, and `f(X_2 ∪ {o*}) = 930 ≥ 500 = (1/2) f(OPT_β)`, yet
     every set in the candidate pool has value at most `490`.
   - *Repair*: Placing `G_i ← S'` before computing `Q` (`augAfterUpdate = true`) restores the
     invariant (`Papers.arxiv_2405_05942.claim1_repaired`). Moreover, **Theorem 1 (`th:po`) holds
     as stated even for the literal line order** (`Papers.arxiv_2405_05942.evoSMC_half_approx`),
     proved via an adaptive coupling that targets `o*` directly whenever
     `f(G_ω ∪ {o*}) ≥ (1/2) f(OPT_β)`.

2. **Implicit WLOG disjunction in Lemma 3 (`lem:Xt`, `main.tex:853-857`)**:
   Even with the corrected update line order, the displayed inequality
   `f(X_t) ≥ (c(X_t) / (2 (c(OPT_β) - c(o*)))) * f(OPT_β)` does not hold unconditionally for every
   `t ∈ [1, T]` once a `1/2`-approximate solution has already been admitted into the pool (a
   caveat noted informally in the surrounding proof text via Claim 1).
   - *Counterexample*: `Papers.arxiv_2405_05942.lemma3_bare_counterexample` exhibits a 3-step
     execution on the 4-element coverage instance (for both update orders) with `ω(3) = 2` and
     `X_3 = G_2 = {0, 2}` where `f(X_3) = 476 < 670 = (c(X_3) / (2 (c(OPT_β) - c(o*)))) * f(OPT_β)`.
   - *Repair*: Making the WLOG disjunction explicit—either `bestVal ≥ (1/2) f(OPT_β)` or the
     density invariant holds—yields `Papers.arxiv_2405_05942.lemma3_disjunctive_invariant`.

3. **Off-by-one initialization `ℓ ← 1` in Algorithm 2 and Claim 2 (`claim:Ft`, `main.tex:1028`, `1068-1071`)**:
   Algorithm 2 initializes `ℓ ← 1` (`main.tex:1028`), increments `ℓ` on each heads flip, and
   increments `ω` when `ℓ mod H = 0` (`main.tex:1032-1035`). Consequently the first phase runs for
   only `H - 1` heads trials rather than `H`, so Claim 2 (`Pr[F_t | E_t] ≥ 1 - ε`) fails on the
   first increment.
   - *Counterexample*: `Papers.arxiv_2405_05942.claim2_literal_counterexample` takes `n = 10`,
     `ε = 19/20`, `p = 1`, giving `H = ⌈10 e log(20/19)⌉ = 2`; the first step triggers `E_0` with
     probability `1` after a single mutation trial, hitting a target element with probability
     `(1/10)(9/10)^9 < 1/20 = 1 - ε`.
   - *Repair*: Initializing `ℓ₀ = 0` ensures every phase has exactly `H` heads trials and proves
     `Papers.arxiv_2405_05942.claim2_repaired`.

4. **Ceiling omission in Lemma 6 (`main.tex:1085-1089`)**:
   Lemma 6 states `Pr[∑ Y_i < H K_β] ≤ ε` under `T ≥ 2 e n K_β log(1/ε) / p`, dropping the ceiling
   on `H = ⌈e n log(1/ε)⌉` and the Chernoff lower-tail requirement `8 log(1/ε) / p`. When
   `e n log(1/ε) < 1`, we can have `T < H K_β`, making the failure event certain.
   - *Counterexample*: `Papers.arxiv_2405_05942.lemma6_literal_counterexample` takes `n = 2`,
     `K_β = 2`, `p = 1`, `ε = 99/100`, `T = 1`, where `2 e n K_β log(1/ε) / p < 1 = T` while
     `H = 1` and `H K_β = 2 > T`, so `Pr[∑ Y_i < H K_β] = 1 > ε`.
   - *Repair*: Using the ceiling-respecting threshold `T ≥ max(2 H K_β / p, 8 log(1/δ) / p)`
     proves `Papers.arxiv_2405_05942.lemma6_repaired` (and `lemma6_repaired_of_ge_two` whenever
     `H K_β ≥ 2`).

5. **WLOG disjunction and multi-phase union bound in Lemma 5 (`lem:Xt-bpo`, `main.tex:1073-1080`)**:
   Bare Lemma 5 omits the WLOG disjunction (so it can fail once a `1/2`-approximation is already in
   the pool) and treats the per-phase probability `1 - ε` from Claim 2 as holding without a union
   bound across the up to `K_β` increments of `ω(t)`.
   - *Counterexample*: `Papers.arxiv_2405_05942.lemma5_bare_counterexample` constructs a 4-element
     modular instance (`O = {0, 1}`, `K_β = 3`, `p = 1`, `ε = 1/2`, `H = 8`, `T = 48`, `t = 30`)
     on which, for both `ℓ₀ ∈ {0, 1}` and both update orders, the bare inequality holds with
     probability at most `(125/128)^30 < 1/2 = 1 - ε`.
   - *Repair*: `Papers.arxiv_2405_05942.lemma5_repaired` proves the disjunctive invariant with
     probability at least `1 - K_β δ` whenever `H ≥ e n log(1/δ)`.

6. **Output index range `[0, n - 1]`, ceiling threshold, and union bound in Theorem 2 (`th:bpo`, `main.tex:1026`, `1060-1063`)**:
   - The output line of Algorithm 2 (`main.tex:1026`) scans indices `j ∈ [0, n - 1]`, omitting slot
     `n`; for `n = 1`, slot `0` remains `∅` throughout execution, so literal Algorithm 2 fails with
     probability `1` for every `ε ∈ (0, 1)` (`Papers.arxiv_2405_05942.theorem2_literal_n1_counterexample`).
   - Even after restoring `[0, n]` output indexing, setting `ℓ₀ = 0`, and choosing either
     augmentation line order, the ceiling-dropped iteration bound `T ≥ 2 e n K_β log(1/ε) / p`
     fails at `n = 16`, `K_β = 16`, `p = 1`, `ε = 1999/2000`, `T = 1`, where reaching `f(X) ≥ 8`
     in one step requires at least `7` bit flips and has probability at most
     `C(16, 7) / 16^7 < 1/2000 = 1 - ε` (`Papers.arxiv_2405_05942.theorem2_ceiling_counterexample`).
   - *Repairs*: With `ℓ₀ = 0`, `[0, n]` output indexing, and ceiling-respecting `T`, we prove two
     sharp forms of Theorem 2 valid for both augmentation line orders:
     - `Papers.arxiv_2405_05942.stEvoSMC_half_approx_unionBound`: keeps the paper's exact
       `H = ⌈e n log(1/ε)⌉` and proves a `1/2`-approximation with probability at least
       `1 - (K_β + 1) ε` (accounting for the union bound over Lemma 6 and up to `K_β` phases).
     - `Papers.arxiv_2405_05942.stEvoSMC_half_approx_rescaled`: rescales `H` to
       `⌈e n log((K_β + 1)/ε)⌉` (with `T ≥ max(2 H K_β / p, 8 log((K_β + 1)/ε) / p)`) to recover
       the exact `1 - ε` confidence guarantee.
