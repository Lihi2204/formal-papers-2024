# Simple Length-Constrained Minimum Spanning Trees (`arXiv:2410.08170`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Simple Length-Constrained Minimum Spanning Trees*
- **Author(s)**: D Ellis Hershkowitz, Richard Z Huang
- **Copyright**: Copyright © 2024 D Ellis Hershkowitz, Richard Z Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.08170 (`arXiv:2410.08170v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all compiled definitions, lemmas, claims, facts, theorems, and proofs of
*Simple Length-Constrained Minimum Spanning Trees* (`arXiv:2410.08170`) unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero
extra axioms. All declarations live under `namespace Papers.arxiv_2410_08170`.

The formalization establishes the paper's results at two levels:

1. **General real-weighted finite graphs** (`Defs.lean` through `MainTheorems.lean`):
   - **Theorem 3.1** (`thm_expectation`): Algorithm 1 (`algStarsPMF`) outputs a spanning tree of
     diameter at most `2 * ⌈3 / ε⌉ * h ≤ (8 / ε) * h` with probability at least `1 - n ^ (-2)`,
     and has expected edge weight at most `(8 * n ^ ε / ε) * OPT_h`.
   - **Theorem 1.1** (`thm_main_probabilistic`): Repeating Algorithm 1 independently
     `d * (⌊log₂ n⌋ + 1)` times (`algStarsAmplifiedPMF`) and returning the lightest feasible output
     succeeds with probability at least `1 - n ^ (-d)`, yielding a spanning tree of diameter at
     most `(8 / ε) * h` and weight at most `(32 * n ^ ε / ε) * OPT_h`.
   - **Section 1.2 Footnote 3** (`rpow_div_ge_log`): For all `n ≥ 1` and `ε > 0`,
     `n ^ ε / ε ≥ log n`.
2. **Genuine Multi-Tape Probabilistic Turing Machine (`IsPPTOn`) realizations**
   (`PolyTimeInstances.lean` through `PolyTime.lean`):
   - **Theorem 3.1** (`thm_expectation_polytime`): `algStarsPPT` is certified strictly
     polynomial-time (`Cslib.Probability.IsPPTOn`) on binary-encoded weighted graphs
     (`LCMSTInstance`) using polynomial-time Bellman–Ford DP, deterministic BFS, and fair coin
     sampling at dyadic probability `2 ^ (-b) ∈ (n ^ (-ε) / 4, n ^ (-ε)]`, achieving diameter at
     most `(8 / ε) * h` with probability at least `1 - n ^ (-2)` and expected weight at most
     `(32 * n ^ ε / ε) * OPT_h`.
   - **Theorem 1.1** (`thm_main_polytime`): `algStarsMainPPT` is certified strictly
     polynomial-time (`Cslib.Probability.IsPPTOn`) on `LCMSTMainInstance` (graph instance plus
     unary failure exponent `d`), achieving simultaneous diameter at most `(8 / ε) * h` and weight
     at most `(128 * n ^ ε / ε) * OPT_h` with probability at least `1 - n ^ (-d)`.

## Upstream Declarations Reused

- **Mathlib**: `SimpleGraph`, `SimpleGraph.Walk`, `SimpleGraph.IsTree`, `SimpleGraph.edist`,
  `SimpleGraph.ediam`, `SimpleGraph.diam`, `SimpleGraph.ediam_le_two_mul_eccent`, `PMF`,
  `Real.rpow`, `Real.exp`, `Real.log`.
- **PaperLib**: `SimpleGraph.IsBFSTree`
  (`PaperLib.Combinatorics.StructuralDecomposition.ProductStructure.BFSTree`).
- **CslibFrontier**:
  - `SimpleGraph.IsSpanningTree`, `SimpleGraph.edgeWeightSum`,
    `SimpleGraph.edgeWeightSum_eq_sum_edgeFinset`
    (`CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree`),
  - `SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one`
    (`CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric`),
  - `Cslib.Algorithms.Lean.Euler.eulerCircuit` and `isEulerCircuit_eulerCircuit`
    (`CslibFrontier.Algorithms.Lean.Euler.Circuit`),
  - `Cslib.Probability.IsPPTOn`, `IsPPTOn.of_seeded`, `IsPPTOn.replicate`, `IsPPTOn.map`,
    `IsPPTOn.map_with`, `IsPPTOn.preprocess`
    (`CslibFrontier.Computability.Probabilistic.*`),
  - `Turing.MultiTapeTM.ComputableInPolyTime` and combinators (`foldlWith`, `iterateWith`,
    `mapWithInput`, `findWithInput`, `anyWithInput`, `bitsRowsWithInput`, `bitsAllWithInput`,
    `unary_log_two`, `binary_lt'`, `binary_sum`, etc.),
  - `Cslib.BitString.sampleList`, `Cslib.OracleComp.replicate`,
    `Cslib.ProbComp.toOuterMeasure_replicate_forall`, and `Cslib.Probability.PMF.*`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2410_08170.lean` | Public root module re-exporting all submodules. |
| `Papers/arxiv_2410_08170/Defs.lean` | LC-MST definitions, `optWeight`, `hopDist`, `bfsForest`, and probabilistic Algorithm 1 (`algStarsPMF`, `algStarsAmplifiedPMF`). |
| `Papers/arxiv_2410_08170/Diameter.lean` | Round-state invariants and Lemma 3.2 (`lemma_randstarsfeasiblediameter`). |
| `Papers/arxiv_2410_08170/EulerTour.lean` | Definitions 3.3–3.5 (`EulerianTourCycle`, contracted cycles, charging potential) and Fact 3.7 (`fact_sumofexps*`). |
| `Papers/arxiv_2410_08170/WeightAnalysis.lean` | Claim 3.6 (`claim_med`), Claim 3.8 (`claim_hard`), and Lemma 3.9 (`lemma_randstarscost`). |
| `Papers/arxiv_2410_08170/MainTheorems.lean` | Theorem 3.1 (`thm_expectation`), Theorem 1.1 (`thm_main_probabilistic`), Footnote 3 (`rpow_div_ge_log`), and 4-vertex witnesses. |
| `Papers/arxiv_2410_08170/PolyTimeInstances.lean` | `LCMSTInstance`, encodings, dyadic coin bounds, polynomial-time BFS (`bfsTreeMat`), and `matEdgeWeightSum`. |
| `Papers/arxiv_2410_08170/PolyTimeBellmanFord.lean` | Polynomial-time Bellman–Ford DP layers, path reconstruction, and nearest sampled vertex computation. |
| `Papers/arxiv_2410_08170/PolyTimeBFCorrect.lean` | Exact correctness linking Bellman–Ford DP to `hopDist`, `detPathGraph`, and `detNearest`. |
| `Papers/arxiv_2410_08170/PolyTimeRounds.lean` | Single-run `ProbComp` realizations (`algStarsRunPPT`, `algStarsPPT`), `IsPPTOn` certificates, and distributional equivalence with `algStarsWithPMF`. |
| `Papers/arxiv_2410_08170/PolyTime.lean` | Polynomial-time Theorems 3.1 & 1.1 (`thm_expectation_polytime`, `thm_main_polytime`), `algStarsMainPPT`, and 4-vertex discrete witnesses. |

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2410_08170.*`) |
| :--- | :--- |
| Theorem 1.1 (`\label{thm:main}`, lines 273–275 & 369) | `thm_main_probabilistic` (arbitrary real weights), `thm_main_polytime` (`IsPPTOn` Multi-Tape PTM) |
| Section 1.2 Footnote 3 (line 308) | `rpow_div_ge_log` |
| Algorithm 1 (`\label{alg:stars}`, lines 338–361) | `algStarsPMF`, `algStarsWithPMF`, `algStarsPPT`, `algStarsMainPPT` |
| Theorem 3.1 (`\label{thm:expectation}`, lines 365–367) | `thm_expectation` (arbitrary real weights), `thm_expectation_polytime` (`IsPPTOn` Multi-Tape PTM) |
| Lemma 3.2 (`\label{lemma:randstarsfeasiblediameter}`, lines 370–381) | `lemma_randstarsfeasiblediameter`, `lemma_randstarsfeasiblediameter_general` |
| Definition 3.3 (`\label{defn:etc}`, lines 406–412) | `EulerianTourCycle`, `exists_eulerianTourCycle` |
| Definition 3.4 (`\label{defn:cetc}`, lines 423–429) | `contractedIndices`, `contractedEdgeWeight`, `contractedPathWeight`, `sum_contractedEdgeWeight_eq`, `hopDist_le_contractedPathWeight` |
| Definition 3.5 (`\label{defn:etcharging}`, lines 445–451) | `nextSampledStep`, `nextSampledPos`, `chargingWeight`, `chargingPotential` |
| Claim 3.6 (`\label{claim:med}`, lines 501–512) | `claim_med`, `claim_med_with` |
| Fact 3.7 (`\label{fact:sumofexps}`, lines 515–518 & Appendix A lines 584–598) | `fact_sumofexps_counterexample`, `fact_sumofexps_general`, `fact_sumofexps` |
| Claim 3.8 (`\label{claim:hard}`, lines 521–565) | `claim_hard`, `claim_hard_conditional` |
| Lemma 3.9 (`\label{lemma:randstarscost}`, lines 569–574) | `lemma_randstarscost`, `lemma_randstarscost_general` |
| Non-vacuity joint-hypothesis witnesses (4-vertex weighted `K_4`) | `witness_optWeight_ge_three`, `witness_thm_expectation`, `witness_thm_main`, `witnessInstance_valid`, `witness_thm_expectation_polytime`, `witness_thm_main_polytime` |

## Formalization Notes

1. **Fact 3.7 (`\label{fact:sumofexps}`, `main.tex:515–518` and Appendix A `main.tex:584–598`, `arXiv:2410.08170`)**:
   The statement writes that for all $M, N > 0$,
   $\sum_{j=0}^{N-1} \sum_{k=0}^{N-1} e^{(-j-k)/M} \le O(M^2)$.
   As stated for arbitrary $M \in (0, 1)$, no universal constant $C$ satisfies
   $\sum_{j=0}^{N-1} \sum_{k=0}^{N-1} e^{(-j-k)/M} \le C M^2$, because the $(j, k) = (0, 0)$ term
   alone equals $1$ while $C M^2 \to 0$ as $M \to 0^+$. In Appendix A, the bucket-counting step
   estimates $|B_a| = |[aM, (a+1)M) \cap \mathbb{Z}|$ by $M$, whereas for $M < 1$ a bucket can
   contain $1 > M$ integer (e.g., $0 \in B_0$).
   - **Disproof under the literal $M > 0$ hypothesis**:
     `Papers.arxiv_2410_08170.fact_sumofexps_counterexample` proves that for every $C \in \mathbb{R}$,
     there exist $M > 0$ and $N \ge 1$ such that
     $C \cdot M^2 < \sum_{j=0}^{N-1} \sum_{k=0}^{N-1} e^{(-j-k)/M}$.
   - **Sharp repairs**:
     `Papers.arxiv_2410_08170.fact_sumofexps_general` proves
     $\sum_{j=0}^{N-1} \sum_{k=0}^{N-1} e^{(-j-k)/M} \le (1 + M)^2$ for all $M > 0$ and $N \in \mathbb{N}$;
     `Papers.arxiv_2410_08170.fact_sumofexps` deduces the clean bound $\le 4 M^2$ for all
     $M \ge 1$ and $N \in \mathbb{N}$. All in-paper applications set $M = n^\varepsilon \ge 1$ (or
     $M = 1/p \ge 1$), so every downstream claim (Claim 3.8, Lemma 3.9, Theorems 3.1 and 1.1)
     holds in full without modification.

2. **Round-index notation in Definitions 3.4–3.5 (`main.tex:426, 446`, `arXiv:2410.08170`)**:
   In Definition 3.4, the active vertex set of $C_i$ is defined as
   $V_i = \{v^\pi : v \in S_{i-1} \cap V^\pi\}$ (so $t_i = |V_i| = |S_{i-1}|$, rather than the
   typographical $|V_{i-1}|$ on line 426), and in Definition 3.5 the unsampled vertices charged in
   round $i$ are $S_{i-1} \setminus S_i$ on $C_i$ (as clarified in the proof of Claim 3.8 on
   line 525, rather than $V_{i-1} \setminus V_i$ on line 446). Our formalization follows the
   consistent active-set semantics $S_{i-1} \setminus S_i$ on $C_i$.

3. **Explicit parameter range and dyadic sampling in the Multi-Tape PTM formalization**:
   For $0 < \varepsilon \le 1$, the round count is formalized explicitly as
   `⌈3 / ε⌉` (`algStarsRoundCount ε` on arbitrary graphs, and `algRoundCount inst = ⌈3 * epsDen / epsNum⌉`
   on rational `ε = epsNum / epsDen`), giving the concrete diameter constant `2 * ⌈3 / ε⌉ * h ≤ (8 / ε) * h`.
   In the strict Multi-Tape PTM realizations (`algStarsPPT`, `algStarsMainPPT`), irrational sampling
   probabilities $n^{-\varepsilon}$ are realized using `b = ⌈ε * (⌊log₂ n⌋ + 1)⌉` fair coins per
   vertex per round, giving dyadic sampling probability
   $2^{-b} \in (n^{-\varepsilon}/4, n^{-\varepsilon}]$ (`dyadicProb_le_rpow`, `two_div_dyadicProb_le`).
   This preserves the exact $1 - n^{-2}$ (resp. $1 - n^{-d}$) success probabilities and the exact
   $(8 / \varepsilon) h$ diameter bound while increasing only the explicit leading constant in the
   weight approximation by a factor of $4$ (from $8 n^\varepsilon / \varepsilon$ to
   $32 n^\varepsilon / \varepsilon$ in Theorem 3.1, and from $32 n^\varepsilon / \varepsilon$ to
   $128 n^\varepsilon / \varepsilon$ in Theorem 1.1), matching the paper's $O(n^\varepsilon / \varepsilon)$
   and $O(1 / \varepsilon)$ bounds.
