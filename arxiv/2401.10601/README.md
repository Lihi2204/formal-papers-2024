# Influential Slot and Tag Selection in Billboard Advertisement (`arXiv:2401.10601`)

## Source & Attribution

- **Title**: *Influential Slot and Tag Selection in Billboard Advertisement*
- **Author(s)**: Dildar Ali, Suman Banerjee, Yamuna Prasad
- **Copyright**: Copyright © 2024 Dildar Ali, Suman Banerjee, Yamuna Prasad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.10601 (`arXiv:2401.10601`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This package formalizes the definitions, algorithms, complexity reduction, and theoretical
analysis of *Influential Slot and Tag Selection in Billboard Advertisement* (`arXiv:2401.10601`)
in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Definitions 1–4 (`Def:Influence`, `Def:tag_aggregation`, `Def:Aggregated_Influence`,
  `Def:Problem1`)** and structural properties of `φ` and `Φ` (non-negativity, bi-monotonicity,
  coordinate-wise submodularity, optimal-selection existence, and exhaustive-search cardinality)
  are proved in full.
- **Theorem 1 (`Th:1`)** (`NP`-hardness of the Context-Dependent Influential Billboard Slot
  Selection Problem) is proved via a polynomial-time many-one reduction from
  `Cslib.Complexity.VertexCover` (`Cslib.Complexity.VertexCover_npHard`), both for general
  `[0, 1]` probabilities and for strictly positive `(0, 1)` probabilities.
- **Algorithm 1 (`Algo:4`)**, Orthant-Wise Incremental Greedy, Lazy Greedy skipping correctness,
  **Lemma 1 (`lemma:4`)** (evaluation count `O((a + b) log (1 / ε))`), **Lemma 2 (`Lemma:5`)**
  (one-step expected marginal gain bound), and the resulting single-loop `(1 - 1/e - ε)` expected
  approximation guarantee are proved in full.
- **Theorem 2 (`Th:3`, `main.tex:201-203`)** is **formally refuted** under all standing and local
  hypotheses: neither Algorithm 1 nor Orthant-Wise Incremental Greedy nor exact global
  optimization of Equations (5)–(8) admits any positive constant approximation factor. See
  `## Refuted Key Results` and `## Formalization Notes` below.
- Section 4 (`Sec:EE`, `main.tex:244-385`) consists solely of empirical Python experiments on NYC
  and LA datasets and contains no mathematical theorems to formalize.

## Refuted Key Results

- **Theorem 2 (`Th:3`, `main.tex:201-203`, `arXiv:2401.10601`)**: Refuted by
  `Papers.arxiv_2401_10601.theorem_3_refuted_algorithm1` (every `ε ∈ (0, 1 - 1/e)`),
  `Papers.arxiv_2401_10601.theorem_3_refuted_algorithm1_default_eps` (Algorithm 1's hardcoded
  `ε = 0.01`, `main.tex:156`), and
  `Papers.arxiv_2401_10601.theorem_3_refuted_algorithm1_any_factor` (every `c > 0` and
  `ε ∈ (0, 1)`), with standing-hypothesis non-vacuity witnessed by
  `Papers.arxiv_2401_10601.theorem_3_standing_hypotheses_nonvacuous`; the same construction
  shows that even Orthant-Wise Incremental Greedy
  (`Papers.arxiv_2401_10601.orthant_incremental_greedy_no_constant_approx`) and exact global
  optimization of Equations (5)–(8) (`main.tex:130-143`,
  `Papers.arxiv_2401_10601.orthant_exact_no_constant_approx`) admit no positive constant
  approximation factor.

Downstream results not formalized (depend on refuted Theorem 2): None (Section 4 consists solely
of empirical experiments on NYC and LA datasets).

## Formalization Notes

1. **Approximation guarantee of Algorithm 1 (`Theorem 2`, `Th:3`, `main.tex:201-242`,
   `arXiv:2401.10601`)**:
   In the proof of Theorem 2 (`main.tex:226-233`), induction over Loop 1 establishes the
   single-coordinate bound
   `𝔼[Φ(S'_k, {h'})] ≥ (1 - 1/e - ε) * Φ(S^OPT, {h'})`
   for the fixed singleton default tag set `{h'}` (formalized in
   `Papers.arxiv_2401_10601.algorithm1_first_loop_expected_approx`). However, Equation (17)
   (`main.tex:228`) replaces `{h'}` by `H^A`, and Equation (18) (`main.tex:232`) chains this with
   Loop 2's conditional bound `𝔼[Φ(S'_k, H'_ℓ) | S'_k] ≥ (1 - 1/e - ε) * Φ(S'_k, H^OPT)` to
   conclude `(1 - 1/e - ε)² * Φ(S^OPT, H^OPT)`. Those two bounds do not chain because `S'_k` is
   selected using only the default tag `{h'}`, which need not reflect high-influence slot-tag
   interactions on `H^OPT`.

   In `Refutation.lean`, for any `ε ∈ (0, 1)` and any `c > 0`, we construct an explicit valid
   instance (`counterexampleInstance`, with joint standing-hypothesis non-vacuity witnessed by
   `Papers.arxiv_2401_10601.theorem_3_standing_hypotheses_nonvacuous`) with `2` users,
   `M + 1 ≥ 3` candidate slots, `M + 1 ≥ 3` candidate tags, default slot `s₀`, default tag `h₀`,
   budgets `k = 1`, `ℓ = 1`, and strictly positive probabilities
   `Pr(u, b | c) ∈ {δ, 2δ, 1 - δ} ⊂ (0, 1)`. Every decoy slot beats the optimal slot on `{h₀}`
   (`2δ > δ`) and every decoy tag beats the optimal tag on `{s₀}` (`2δ > δ`), while only
   `(s_*, h_*)` achieves `1 - δ`. Choosing `M` so the sample size is at least `2` ensures by
   pigeonhole that every random sample contains a decoy; thus **every** outcome in the support of
   Algorithm 1 (and hence its expectation) achieves at most `16δ`, whereas
   `Φ(S^OPT, H^OPT) = 2(1 - δ)`. This proves
   `Papers.arxiv_2401_10601.theorem_3_refuted_algorithm1_any_factor`,
   `Papers.arxiv_2401_10601.theorem_3_refuted_algorithm1`, and
   `Papers.arxiv_2401_10601.theorem_3_refuted_algorithm1_default_eps`. The same counterexample
   refutes Orthant-Wise Incremental Greedy
   (`Papers.arxiv_2401_10601.orthant_incremental_greedy_no_constant_approx`) and even exact
   global maximization of Equations (5)–(8)
   (`Papers.arxiv_2401_10601.orthant_exact_no_constant_approx`).

2. **Coordinate-wise submodularity vs. joint bisubmodularity (`main.tex:61, 66, 388`,
   `arXiv:2401.10601`)**:
   The abstract, introduction (citing Schoot Uiterkamp 2024), and conclusion describe the
   aggregated influence function `Φ(S, H')` as bi-submodular. We prove that `Φ` is nonnegative,
   bi-monotone, and **coordinate-wise submodular** — i.e., `S ↦ Φ(S, H')` is submodular for every
   fixed `H'` (`isSubmodular_aggregatedInfluence_slots`) and `H' ↦ Φ(S, H')` is submodular for
   every fixed `S` (`isSubmodular_aggregatedInfluence_tags`). On the other hand, `Φ` is **not**
   jointly (Fujishige) bisubmodular on `2^{BS} × 2^H`, as shown by the explicit strictly positive
   counterexample `Papers.arxiv_2401_10601.not_isJointlyBisubmodular_aggregatedInfluence`.

3. **Minor typographical and accounting clarifications in `main.tex`**:
   - *Algorithm 1, Loop 2 (`main.tex:165`)*: Line 165 prints `H'' ← H'' ∪ {h*}` instead of
     `H' ← H' ∪ {h*}`, whereas Eq. (6) (`main.tex:134`), lines 163–164, and line 232 intend
     updating `H'`. Our `algorithm1PMF` implements the intended update `H' ← H' ∪ {h*}`; the
     refutation of Theorem 2 holds under this corrected algorithm.
   - *Lemma 1 (`lemma:4`, `main.tex:192-194`)*: In the unrounded continuous sample-size model,
     the four `for` loops perform exactly `4(a + b) log(1 / ε)` influence evaluations
     (`lemma_4_eval_count_exact`). With discrete ceiling sample sizes
     `⌈(a / k) log(1 / ε)⌉` and `⌈(b / ℓ) log(1 / ε)⌉` plus the two final-branch comparisons on
     `main.tex:179`, the evaluation count is bounded between `4(a + b) log(1 / ε)` and
     `10(a + b) log(1 / ε)` for `1 ≤ k ≤ a`, `1 ≤ ℓ ≤ b`, `0 < ε ≤ e⁻¹`, proving the asymptotic
     `O((a + b) log(1 / ε))` bound (`lemma_4_eval_count_bigO`).
   - *Lazy Greedy prose (`main.tex:147`)*: The text states "marginal gain of the `i`-th slot is
     less than that of the `(i+1)`-th slot" where Minoux's accelerated greedy pruning requires
     the recomputed marginal gain of the `i`-th slot to be **at least** the stale upper bound of
     the `(i+1)`-th slot (`lazyGreedy_skip_correct`).
   - *Notation typos*: Equation (3) (`main.tex:102`) writes `Pr(u | H')` omitting `S`, and
     Lemma 2 (`Lemma:5`, `main.tex:198`) writes `{H'}` for the fixed default tag set `{h'}` of
     Loop 1.

## Main Definitions and Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2401_10601.*`) | Status |
| :--- | :--- | :--- |
| Def. 1 (`Def:Influence`, L79–85) | `slotInfluence`, `slotInfluence_empty`, `slotInfluence_nonneg`, `monotone_slotInfluence`, `isSubmodular_slotInfluence` | Proved |
| Def. 2 (`Def:tag_aggregation`, L89–95) | `independentTagAggProb`, `tagAggProb`, `tagAggProb_eq_one_sub_prod_prod` | Proved |
| Def. 3 (`Def:Aggregated_Influence`, L98–105) | `aggregatedInfluence`, `aggregatedInfluence_empty_right`, `aggregatedInfluence_nonneg`, `aggregatedInfluence_mono`, `isSubmodular_aggregatedInfluence_slots`, `isSubmodular_aggregatedInfluence_tags`, `not_isJointlyBisubmodular_aggregatedInfluence` | Proved (with joint-bisubmodularity note) |
| Def. 4 (`Def:Problem1`, L109–115) | `ContextDependentBillboardInstance`, `IsFeasibleSelection`, `IsOptimalSelection`, `exists_optimalSelection`, `card_feasibleSelections` | Proved |
| Thm. 1 (`Th:1`, L118–120) | `CDIBSSDecision`, `CDIBSSPositiveDecision`, `theorem_1_cdibss_npHard`, `theorem_1_cdibssPositive_npHard` | Proved |
| Orthant-Wise Incremental & Lazy Greedy (L127–147) | `orthantIncrementalGreedy`, `orthantIncrementalGreedy_pass1_approx` .. `pass4_approx`, `lazyGreedy_skip_correct`, `lazyGreedy_skip_slots`, `lazyGreedy_skip_tags` | Proved |
| Algorithm 1 (`Algo:4`, L151–187) | `stochasticSampleSize`, `stochasticGreedyStepPMF`, `stochasticGreedyLoopPMF`, `algorithm1PMF` | Defined |
| Lemma 1 (`lemma:4`, L192–194) | `algorithm1LoopEvalCount`, `algorithm1TotalEvalCount`, `lemma_4_eval_count_exact`, `lemma_4_eval_count_bigO` | Proved |
| Lemma 2 (`Lemma:5`, L197–199) | `stochasticGreedyStep_expected_gain_ge`, `lemma_5_first_loop_expected_gain`, `stochasticGreedyLoop_expected_approx`, `algorithm1_first_loop_expected_approx` | Proved |
| Thm. 2 (`Th:3`, L201–242) | `theorem_3_standing_hypotheses_nonvacuous`, `theorem_3_refuted_algorithm1`, `theorem_3_refuted_algorithm1_default_eps`, `theorem_3_refuted_algorithm1_any_factor`, `orthant_incremental_greedy_no_constant_approx`, `orthant_exact_no_constant_approx` | Refuted |

## Modules

- `Papers/arxiv_2401_10601.lean` — Umbrella re-export module.
- `Papers/arxiv_2401_10601/Defs.lean` — Database carriers, Definitions 1–4, monotonicity, coordinate-wise submodularity, joint-bisubmodularity counterexample, and exhaustive-search enumeration count.
- `Papers/arxiv_2401_10601/Hardness.lean` — Decision problem encodings and polynomial-time reduction from `Cslib.Complexity.VertexCover` proving Theorem 1 (`Th:1`).
- `Papers/arxiv_2401_10601/Greedy.lean` — Incremental, Lazy, and Stochastic Greedy (Algorithm 1), Lemma 1 (`lemma:4`), Lemma 2 (`Lemma:5`), and single-loop `(1 - 1/e - ε)` approximation bounds.
- `Papers/arxiv_2401_10601/Refutation.lean` — Standing-hypothesis non-vacuity witness and Case-2 refutations of Theorem 2 (`Th:3`) for Algorithm 1, Incremental Greedy, and Exact Orthant-Wise Optimization.
