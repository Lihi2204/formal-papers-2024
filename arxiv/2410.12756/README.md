# Prophet Upper Bounds for Online Matching and Auctions (`arXiv:2410.12756`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of José Soto and Victor Verdugo, *Prophet Upper Bounds for Online Matching and
Auctions* (`arXiv:2410.12756`, 2024), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Prophet Upper Bounds for Online Matching and Auctions*
- **Author(s)**: José Soto, Victor Verdugo
- **Copyright**: Copyright © 2024 José Soto, Victor Verdugo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.12756 (`arXiv:2410.12756v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2410_12756` and are re-exported from
`Papers/arxiv_2410_12756.lean`:

- `Papers/arxiv_2410_12756/Defs.lean`: Core online 2-bounded auction and prophet matching model
  on finite `SimpleGraph`s, matching feasibility equivalence with Mathlib's
  `SimpleGraph.Subgraph.IsMatching` (`isFeasibleAllocation_iff_inj_and_isMatching`), independent
  product distributions (`jointDist`, `IsIID`, `IsSingleMinded`, `IsSimpleEdgeArrival`), adaptive
  randomized `OnlineAlgorithm`s, fixed-order and random-order trace semantics
  (`expectedWeightOrder`, `expectedWeightRandomOrder`), offline benchmark `expectedOpt`, and the
  one-step random-order Bellman decomposition (`expectedWeightUniformSub_eq_step`).
- `Papers/arxiv_2410_12756/AdversarialAuction.lean`: **Theorem 1(a)** (`4 / 11` adversarial-order
  upper bound for 2-bounded auctions on the diamond graph `diamondGraph`), plus concrete
  non-degenerate `OnlineAlgorithm` witness `greedyDiagAlg` (`greedyDiagAlg_advAuction_weight`).
- `Papers/arxiv_2410_12756/AdversarialMatching.lean`: **Theorem 1(b)** (`0.418928`
  adversarial-order upper bound for simple-graph edge-arrival prophet matching on `k24DiagGraph`).
- `Papers/arxiv_2410_12756/RollingParticle.lean`: Finite-`m` telescoping rolling-particle DP engine
  (`rpV0`, `rpV1`, `rpV2`, convex antiderivatives `rpF1`, `rpF2Match`, `rpF2Auction`, Bernoulli
  offline lower bound `bernoulli_offline_lower_bound`) and the **Section 4 warm-up** (`√3 - 1`
  single-choice prophet-secretary upper bound).
- `Papers/arxiv_2410_12756/ProphetSecretaryMatching.lean`: **Theorem 2(a)** (parametric
  `(1 + √2 + 3λ + 3λ³) / (3λ²(λ + 2))` prophet-secretary matching upper bound on `path4Graph`,
  sharp numerical corollary `0.6713554`, and counterexample witness
  `psMatchRatio_gt_printed_six_decimals` for the 6-decimal rounded value `0.671355`).
- `Papers/arxiv_2410_12756/ProphetSecretaryAuction.lean`: **Theorem 2(b)** (`0.596774`
  prophet-secretary upper bound for 2-bounded auctions on `diamondGraph`).
- `Papers/arxiv_2410_12756/ProphetIIDLemma.lean`: **Lemma 1** (4-cycle prophet IID instance `I_q`
  on `cycle4Graph`: edge probability `1 / 2`, online upper bound `2 - 2 ^ (-(q - 1))`, and exact
  offline expected maximum matching `F(1) = 1`, `F(2) = 11 / 6`, `F(q) = 2 - 4 / 6 ^ q` for
  `q ≥ 3`).
- `Papers/arxiv_2410_12756/ProphetIIDOnline.lean`: Finite-`m` online DP upper bound and
  1-Lipschitz additive ODE comparison for the prophet IID 2-bounded auction instance `J_{m,λ,θ}`.
- `Papers/arxiv_2410_12756/ProphetIID.lean`: Exact offline expectation `expectedOpt_iidAuction_eq`
  via Lemma 1(c), asymptotic convergence to `iidOptLimit`, certified Taylor ratio bound
  `iidRatio_witness_lt`, and **Theorem 2(c)** (`0.686641` prophet IID upper bound for 2-bounded
  auctions under every arrival order).

## Main Results

| Source claim (`main.tex`) | Lean declaration (`Papers.arxiv_2410_12756.*`) | Statement summary |
| --- | --- | --- |
| Theorem 1(a) (`thm:upper-bounds-matching-adversarial`, L188) | `theorem_1a_adversarial_auction_upper_bound` | `4 / 11` adversarial-order bound for 2-bounded auctions |
| Theorem 1(b) (`thm:upper-bounds-matching-adversarial`, L189) | `theorem_1b_adversarial_matching_upper_bound` | `0.418928` adversarial-order bound for prophet matching |
| Theorem 1(b) parametric (`sec:2bca-adversarial`, L403–409) | `theorem_1b_adversarial_matching_parametric` | `1 / F(p, q)` bound for `0 < p < q < r(p, q) < 1 / 2` |
| Section 4 warm-up (`sec:rolling`, L429) | `section4_single_choice_prophet_secretary_bound` | `√3 - 1` single-choice prophet-secretary bound |
| Theorem 2(a) parametric (`sec:2bca-ro`, L495) | `theorem_2a_prophet_secretary_matching_parametric` | `G(λ) = (1 + √2 + 3λ + 3λ³) / (3λ²(λ + 2))` for `λ ≥ 1 + 1/√2` |
| Theorem 2(a) (`thm:upper-bounds-matching`, L205, L496) | `theorem_2a_prophet_secretary_matching_upper_bound` | Sharp `0.6713554` prophet-secretary matching bound (see note below) |
| Theorem 2(b) (`thm:upper-bounds-matching`, L206) | `theorem_2b_prophet_secretary_auction_upper_bound` | `0.596774` prophet-secretary bound for 2-bounded auctions |
| Theorem 2(b) parametric (`sec:2bca-ro`, L602) | `theorem_2b_prophet_secretary_auction_parametric` | `(6λ³ + 6λ - 1) / (6λ²(λ + 2))` for `λ ≥ 1` |
| Lemma 1(a) (`lem:2bca-iid`, L612) | `lemma_1a_edge_prob` | Each 4-cycle edge has probability `1 / 2` in `I_q` |
| Lemma 1(b) (`lem:2bca-iid`, L613) | `lemma_1b_online_bound`, `lemma_1b_online_bound_randomOrder` | Online expected weight on `I_q` is `≤ 2 - (1/2) ^ (q - 1)` |
| Lemma 1(c) (`lem:2bca-iid`, L614) | `lemma_1c_offline_opt` | `OPT(I_q) = 1, 11/6, 2 - 4 / 6^q` (`q = 1, 2, ≥ 3`) |
| Theorem 2(c) (`thm:upper-bounds-matching`, L207) | `theorem_2c_prophet_iid_auction_upper_bound` | `0.686641` prophet IID bound for 2-bounded auctions (all orders) |
| Theorem 2(c) parametric (`sec:2bca-ro`, L733) | `theorem_2c_prophet_iid_auction_parametric` | `iidRatio lam th` bound for `λ ≥ 1`, `θ > 0`, `s*(λ, θ) < 1` |

## Formalization Notes

- **Theorem 2(a) 6-decimal rounding (`main.tex:205, 495-496`, `arXiv:2410.12756`)**: The closed-form
  competitive-ratio bound derived in Section 5 (`sec:2bca-ro`, `main.tex:495`) is
  `G(λ) = (1 + √2 + 3λ + 3λ³) / (3λ²(λ + 2))` for `λ ≥ 1 + 1 / √2`. Its global minimum over
  `λ > 0` is `0.6713553893...` (attained at `λ ≈ 2.2786085`), which rounds to nearest 6 decimals as
  `0.671355` (`main.tex:205, 496`) and to 4 decimals as `0.6714` (abstract, `main.tex:158`).
  Because the exact minimum strictly exceeds `0.671355`, no parameter `λ > 0` achieves
  `G(λ) ≤ 0.671355`; this is formally verified by `psMatchRatio_gt_printed_six_decimals`.
  Accordingly, the formalization proves the exact parametric bound for every `λ ≥ 1 + 1 / √2` and
  `γ > G(λ)` (`theorem_2a_prophet_secretary_matching_parametric`) together with the sharp numerical
  corollary for every `γ ≥ 0.6713554` (`theorem_2a_prophet_secretary_matching_upper_bound`,
  witnessed at `λ = 22786 / 10000` by `psMatchRatio_witness_lt`).
- **Theorem 1(b) parameter rounding (`main.tex:408`, `arXiv:2410.12756`)**: In the proof of
  Theorem 1(b), the printed rounded parameter pair `(p, q) = (0.299130, 0.364352)` gives
  `1 / F(0.299130, 0.364352) ≈ 0.41892876 > 0.418928` (verified by
  `inv_advMatchPoly_printed_params_gt`). The theorem statement itself (`< 0.418928`) holds
  literally and is proved using the exact rational pair `(p, q) = (149 / 500, 9 / 25) = (0.298, 0.36)`,
  which satisfies `1 / F(149 / 500, 9 / 25) ≈ 0.41892798 < 0.418928` (`inv_advMatchPoly_witness_lt`).
- **Finite-`m` discrete proofs and graph labeling**: For Sections 4 and 5, all online and offline
  bounds are proved directly at finite `m` via exact discrete dynamic programs, convex
  antiderivatives, and Bernoulli/exponential error bounds rather than continuum Poisson-arrival
  heuristics. On the 4-vertex diamond graph `diamondGraph` (`Fin 4`), the diagonal is labeled
  `s(0, 2)` and the 4-cycle edges are `s(0, 1), s(1, 2), s(2, 3), s(3, 0)` (graph-isomorphic to
  the paper's `{a, b, c, d}` labeling with diagonal `{b, d}`).

## Upstream Libraries Used

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.Subgraph.IsMatching`, `PMF`, `PMF.ofFintype`,
  `PMF.map`, `Real.exp_bound'`, `Real.sum_le_exp_of_nonneg`, `Real.add_one_le_exp`,
  `Real.tendsto_one_add_div_pow_exp`.
- **`Cslib`**: `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.uniformOfFinset`.
- **`CslibFrontier`**: `Cslib.Probability.PMF.tsum_bind_mul`, `Cslib.Probability.PMF.tsum_map_mul`,
  `Real.exp_neg_le_one_sub_add_sq_div_two`.
