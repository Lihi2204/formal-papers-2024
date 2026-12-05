# Not All Learnable Distribution Classes are Privately Learnable

Lean 4 formalization of Mark Bun, Gautam Kamath, Argyris Mouzakis, and Vikrant Singhal,
*Not All Learnable Distribution Classes are Privately Learnable* (`arXiv:2402.00267`).

## Source & Attribution

- **Title**: *Not All Learnable Distribution Classes are Privately Learnable*
- **Author(s)**: Mark Bun, Gautam Kamath, Argyris Mouzakis, Vikrant Singhal
- **Copyright**: Copyright © 2024 Mark Bun, Gautam Kamath, Argyris Mouzakis, Vikrant Singhal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.00267 (`arXiv:2402.00267`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

The paper answers the open question of Ashtiani on whether every distribution class learnable in
total variation distance with finitely many samples is also privately learnable under approximate
differential privacy (`(ε, δ)`-DP with `ε ∈ [0, 1]` and `δ = O(1 / n)`). It constructs a family
of trapdoor mixture classes `H_{w, d} = {D_{w, d, p} : p ∈ [0, 1]^d}` over
`{0, 1}^d ∪ {±1, ..., ±d}` and their union `H_w = ⋃_{d ≥ 2} H_{w, d}` over the countable ambient
domain `AmbientSample`.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2402_00267.lean` | Top-level umbrella re-exporting all submodules. |
| `Papers/arxiv_2402_00267/Defs.lean` | Total variation distance `tvDistPMF`, Hamming differential privacy (`IsHammingDP`, recalling `Cslib.Privacy.DifferentiallyPrivate`; Definition 2.1), post-processing (Lemma 2.2), binary product distributions `bernoulliProduct`, trapdoor classes `trapdoorClass` / `trapdoorClassUnion`, and Equation (1) (`tvDistPMF_trapdoorDist`). |
| `Papers/arxiv_2402_00267/Reductions.lean` | Parameter-extraction reduction (Lemma 3.1), pre-processing reduction from binary product mean estimation (Lemma 3.2), and improper-to-proper TV projection via compactness (Remark 3.6). |
| `Papers/arxiv_2402_00267/FingerprintingPrior.lean` | Smooth Beta(3, 3) prior measure on `[1/3, 2/3]^d`, integration-by-parts correlation identity, and multi-dimensional fingerprinting correlation lower bound. |
| `Papers/arxiv_2402_00267/Fingerprinting.lean` | Support-bounded `(ε, δ)`-DP expectation bound (via `Cslib.Privacy.DifferentiallyPrivate.tsum_mul_le`) and self-contained proof of Proposition 3.3 (Lemma 6.2 of Kamath–Li–Singhal–Ullman, COLT 2019). |
| `Papers/arxiv_2402_00267/NonPrivateUpperBound.lean` | Folklore `ℓ₂` concentration for binary product sample means (via `Cslib.Probability.HasBoundedDifferences.pi_ge_mean_add`), Lemma 3.7 (`non_priv_ub`), and the dimension-oblivious non-private learner `nonPrivUniversalAlgo` (`non_priv_universal_ub`). |
| `Papers/arxiv_2402_00267/PrivateLowerBound.lean` | Explicit constant `privateLBConst = 1 / 2160`, Lemma 3.4 (`private_lb_exp`), and Corollary 3.5 (`private_lb_const`) proved via `ℓ₁` ball-center boosting across `O(log(1 / α))` batches with one-corrupted-batch robustness avoiding any `log(1 / α)` loss in `δ`. |
| `Papers/arxiv_2402_00267/MainTheorem.lean` | Hellinger-affinity TV lower bound (via `Cslib.Probability.PMF.sum_min_toReal`), refutation of literal Theorem 3.8 Part 1 on `H_{(1/2) C₁}`, literal Theorem 3.8 Part 2, sharp repair of Theorem 3.8 on `H_{(1/4) C₁}`, Theorem 1.2 (`main_thm_informal`), and intended-domain non-vacuity witnesses. |

## Upstream Reuse

The formalization builds directly on `Mathlib`, `Cslib`, and `CslibFrontier`:

- Differential privacy & post-processing: `Cslib.Privacy.DifferentiallyPrivate`,
  `Cslib.Privacy.HammingAdjacent`, `.bind`, `.map`, `.comp`, `.tsum_mul_le`.
- Statistical / total variation distance: `Cslib.Probability.PMF.dist`,
  `Cslib.Probability.PMF.dist_eq`, `Cslib.Probability.PMF.sum_min_toReal`.
- Product distributions, concentration & Fubini resampling: `Cslib.Probability.PMF.pi`,
  `pi_bind`, `pi_map`, `pi_map_eval`, `sum_pi_mul_sum`, `sum_pi_mul_eval`,
  `pi_sum_le_mean_sub_card_mul`, `Cslib.Probability.HasBoundedDifferences.pi_ge_mean_add`,
  `MeasureTheory.integral_integral_update`, `MeasureTheory.measurePreserving_update`.

## Formalization Notes

1. **Mixing weight in Theorem 3.8 Part 1 (`main.tex:574-576`, `arXiv:2402.00267`)**:
   In `main.tex:574-576`, Theorem 3.8 states both parts for the class `H_{(1/2) C₁}` with target
   total variation error `α = (1/2) C₁`, and its proof invokes Lemma 3.7 (`main.tex:585`).
   However, Lemma 3.7 operates on `H_{α / 2, d}` (mixing weight `w = α / 2`), because the first
   mixture component alone can contribute up to `w` to the total variation distance. When the
   mixing weight equals the target error (`w = α`), the literal statement of Part 1 does not hold
   for any `w ∈ (0, 1)` and any finite sample size `n`:
   - `Papers.arxiv_2402_00267.literal_main_theorem_part1_false` (and its specialization
     `Papers.arxiv_2402_00267.literal_main_theorem_3_7_part1_false` at `w = C₁ / 2`, with
     non-vacuity witness `Papers.arxiv_2402_00267.literal_main_theorem_part1_hyp_witness`)
     proves under standard Lean axioms that for every `w ∈ (0, 1)`, every finite `n : ℕ`, and
     every proper (possibly randomized) learner `A` outputting in `H_w`, there exists `D ∈ H_w`
     on which `Pr[d_TV(A(X), D) ≤ w] < 0.9` (in fact `≤ 1 / 2`). Intuitively, outputs in wrong
     dimensions `d' ≠ d` incur TV distance strictly exceeding `w`, while outputs in the true
     dimension `d` under a uniform prior `p ~ Unif({1/3, 2/3}^d)` retain constant coordinatewise
     posterior uncertainty `≥ 1 / (1 + 2^n)`, driving `d_TV(P_{p̂}, P_p) → 1` exponentially fast
     via Hellinger affinity while the second component retains positive `Ω(1 - w)` error.
   - Literal Part 2 (`main.tex:577`) holds verbatim on `H_{(1/2) C₁}` and is formalized in
     `Papers.arxiv_2402_00267.main_theorem_formal_part2_literal` (and even for improper learners).
   - Replacing `H_{(1/2) C₁}` by `H_{(1/4) C₁}` (so that `w = α / 2` for target error
     `α = (1/2) C₁`) provides the sharp repair: `Papers.arxiv_2402_00267.main_theorem_formal`
     proves both `O(1)`-sample non-private proper learnability (Part 1) and finite-sample
     `(ε, δ)`-DP impossibility (Part 2) on `H_{(1/4) C₁}`, and yields the existential separation
     of Theorem 1.2 (`Papers.arxiv_2402_00267.main_thm_informal`) verbatim.

2. **Explicit asymptotic constants**:
   Where `main.tex` uses asymptotic notation (`δ = O(1 / n)`, `α² ≤ O(d)`, `C₁ > 0`,
   `n = O(log(1 / β) / α³)`), the formalization instantiates explicit universal constants:
   - `privateLBConst = 1 / 2160` (`C₁`),
   - `α² ≤ d / 720` and `(n : ℝ) * δ.toReal ≤ 1 / 16` in Proposition 3.3 and Lemma 3.4,
   - `(n : ℝ) * δ.toReal ≤ 1 / 8` in Corollary 3.5, Theorem 3.8, and Theorem 1.2 (avoiding
     division-by-zero totalization at `n = 0`), and
   - `n ≤ 64 * (1 + Real.log (2 / β)) / α³` in Lemma 3.7 (which equals `O(log(1 / β) / α³)` for
     `β ≤ 1 / 2` and remains valid up to `β = 1` where `log(1 / β) = 0`).

## Statement Correspondence

| Source statement (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Definition 2.1 (`def:dp`, `main.tex:396-403`) | `Papers.arxiv_2402_00267.IsDifferentiallyPrivate`, `IsHammingDP`, `isHammingDP_iff_hammingDist_eq_one` | Exact 1:1 match: neighboring datasets differing in at most one coordinate, privacy parameters `ε : ℝ` and `δ : ℝ≥0∞` | Exact `μ(S) ≤ e^ε ν(S) + δ` for all events `S` (and equivalence with `hammingDist X Y ≤ 1`) | Recalls `Cslib.Privacy.DifferentiallyPrivate` and `Cslib.Privacy.HammingAdjacent` directly | Canonical upstream privacy carrier, no smuggled binders, pure DP when `δ = 0` | `FAITHFUL` |
| Lemma 2.2 (`lem:post_processing`, `main.tex:405-408`) | `Papers.arxiv_2402_00267.post_processing`, `post_processing_det` | Exact match: `(ε, δ)`-DP mechanism `M` and arbitrary randomized kernel `P` (or deterministic `f`) | `P ∘ M` (`fun X => (M X).bind P`) is `(ε, δ)`-DP | `IsDifferentiallyPrivate`, `Cslib.Privacy.DifferentiallyPrivate.bind`, `.map` | Standard Lean axioms, universe-polymorphic domains/codomains | `FAITHFUL` |
| Equation (1) (`eq:total_tv1`, `main.tex:453-455`) | `Papers.arxiv_2402_00267.tvDistPMF_trapdoorDist` | Generalizes `w = α / 2` to any `w ∈ [0, 1]`, `d > 0`, `p₁, p₂ ∈ [0, 1]^d` | Exact identity `d_TV(D_{w,d,p₁}, D_{w,d,p₂}) = w * d_TV(P_{p₁}, P_{p₂}) + ((1 - w) / d) * ‖p₁ - p₂‖₁` | `tvDistPMF`, `trapdoorDist`, `bernoulliProduct`, `l1Dist` | Matches `Cslib.Probability.PMF.dist` on finite types; totalized division guarded by `0 < d` | `GENERALIZES` |
| Lemma 3.1 (`lem:reduction1`, `main.tex:444-458`) | `Papers.arxiv_2402_00267.reduction1`, `reduction1_general`, `reduction1_prob` | Exact match on `d ≥ 2`, `α ∈ [0, 1]`, proper `(ε, δ)`-DP `M` on `H_{α/2, d}` with expected TV `≤ α` (`reduction1_general` generalizes to `w ∈ [0, 1)`) | Deterministic extractor produces `(ε, δ)`-DP `T` into `[0, 1]^d` with `E[‖T(X) - p‖₁] ≤ 2 d α` | `IsHammingDP`, `trapdoorClass`, `extractMean`, `pmfExpect`, `l1Dist` | Exact binders, zero smuggled regularity hypotheses, guarded `1 - α / 2 > 0` | `FAITHFUL` |
| Lemma 3.2 (`lem:reduction2`, `main.tex:463-483`) | `Papers.arxiv_2402_00267.reduction2`, `reduction2_construct` | Exact match: `d ≥ 2`, `α ∈ [0, 1]`, `p ∈ [0, 1]^d`, lower bound `n₀ ≤ n` for `(ε, δ)`-DP `ℓ₁`-estimators with error `≤ 2 d α`, proper `(ε, δ)`-DP `M` on `H_{α/2, d}` | `n₀ ≤ n` (via rowwise pre-processing kernel `sampleKernel` / `preprocessDataset`) | `IsHammingDP`, `bernoulliProduct`, `preprocessDataset`, `trapdoorClass` | Preserves `(ε, δ)`-DP via `preprocess_rowwise_dp`; exact distribution transport `pi_bernoulliProduct_bind_preprocessDataset` | `FAITHFUL` |
| Proposition 3.3 (`prop:fingerprinting`, `main.tex:487-491`) | `Papers.arxiv_2402_00267.fingerprinting_lower_bound_mse`, `fingerprinting_lower_bound_mse_div` | `α ≥ 0` (`> 0` in `_div`), `α² ≤ d / 720`, `ε ∈ [0, 1]`, `δ ≠ ⊤`, `n * δ ≤ 1 / 16`, `(ε, δ)`-DP `M` into `[1/3, 2/3]^d` with MSE `≤ α²` on `[1/3, 2/3]^d` | `d / 32 ≤ n * α * ε` and `d / (32 * α * ε) ≤ n` | `InMiddleCube`, `bernoulliProduct`, `IsHammingDP`, `l2DistSq`, `pmfExpect` | Proved from scratch under standard Lean axioms (no megatheorem axioms); exact constant form of `δ = O(1/n)` and `α² ≤ O(d)` | `FAITHFUL` |
| Lemma 3.4 (`lem:private_lb_exp`, `main.tex:496-514`) | `Papers.arxiv_2402_00267.private_lb_exp`, `private_lb_exp_general` | `d ≥ 2`, `0 < α ≤ privateLBConst`, `0 < ε ≤ 1`, `δ ≠ ⊤`, `n * δ ≤ 1 / 16`, proper `(ε, δ)`-DP `M` on `H_{α/2, d}` with expected TV `≤ α` on `[1/3, 2/3]^d` | `√d / (32 √2 * √α * ε) ≤ n` | `privateLBConst`, `trapdoorClass`, `IsHammingDP`, `tvDistPMF`, `pmfExpect` | Uses `reduction2_construct`, clamping contraction, Hölder `l2DistSq_le_mul_l1Dist`, and `fingerprinting_lower_bound_mse` | `FAITHFUL` |
| Corollary 3.5 (`cor:private_lb_const`, `main.tex:522-527`) | `Papers.arxiv_2402_00267.private_lb_const`, `private_lb_const_general` | `d ≥ 2`, `0 < α ≤ privateLBConst`, `0 < ε ≤ 1`, `δ ≠ ⊤`, `n * δ ≤ 1 / 8`, proper `(ε, δ)`-DP `M` on `H_{α/2, d}` with `Pr[d_TV ≤ α] ≥ 9 / 10` on `[1/3, 2/3]^d` | `√d / (392 * log(1 / α) * √α * ε) ≤ n` | `privateLBConst`, `selectCenter`, `trapdoorClass`, `IsHammingDP` | Proved unconditionally under standard Lean axioms via `O(log(1 / α))`-batch `selectCenter` boosting with `δ = O(1 / n)` free of `log(1 / α)` loss | `FAITHFUL` |
| Remark 3.6 (`rem:proper_vs_improper`, `main.tex:529-534`) | `Papers.arxiv_2402_00267.improper_to_proper_dp`, `projectToTrapdoorClass`, `tvDistPMF_projectToTrapdoorClass_le` | `d ≥ 2`, `w ∈ [0, 1]`, arbitrary improper `(ε, δ)`-DP learner `M` on `AmbientSample` with error `≤ α` and success probability `≥ q` | Proper `(ε, δ)`-DP learner `M'` on `H_{w, d}` with error `≤ 2 α` and success probability `≥ q` | `projectToTrapdoorClass`, `exists_closest_trapdoorDist`, `IsHammingDP` | Compactness of `[0, 1]^d` proves minimizer existence without assuming finite enumeration | `FAITHFUL` |
| Lemma 3.7 (`lem:non_priv_ub`, `main.tex:538-568`) | `Papers.arxiv_2402_00267.non_priv_ub`, `non_priv_universal_ub` | `d ≥ 2`, `α ∈ (0, 1]`, `β ∈ (0, 1]`, `p ∈ [0, 1]^d` | Explicit deterministic proper learner `nonPrivAlgo` with `n = nonPrivSampleCount α β ≤ 64 * (1 + log(2 / β)) / α³` achieving `Pr[d_TV ≤ α] ≥ 1 - β` (independent of `d`) | `nonPrivAlgo`, `nonPrivSampleCount`, `sampleMean`, `trapdoorDist` | Folklore `ℓ₂` bound proved from scratch via McDiarmid (`HasBoundedDifferences.pi_ge_mean_add`); `log(2 / β)` handles `β = 1` cleanly | `FAITHFUL` |
| Theorem 3.8 (`thm:main_theorem_formal`, `main.tex:572-593`) | `Papers.arxiv_2402_00267.main_theorem_formal`, `main_theorem_formal_part2_literal`, `literal_main_theorem_part1_false`, `literal_main_theorem_3_7_part1_false` | Part 1 repaired from `H_{(1/2) C₁}` to `H_{(1/4) C₁}` for target error `(1/2) C₁`; Part 2 proved both on `H_{(1/4) C₁}` and literally on `H_{(1/2) C₁}` (even for improper learners) | Part 1: constant-sample proper non-private learner with `Pr[d_TV ≤ C₁ / 2] ≥ 0.9`; Part 2: no finite-sample `(ε, δ)`-DP learner (`ε ∈ [0, 1]`, `n * δ ≤ 1 / 8`); literal Part 1 refuted for all `w ∈ (0, 1)` | `trapdoorClassUnion`, `iidProduct`, `nonPrivUniversalAlgo`, `IsHammingDP`, `privateLBConst` | Public standard-Lean-axioms disproof of literal Part 1 + non-vacuity witness `literal_main_theorem_part1_hyp_witness` + sharp repair + intended-domain witness `witness_intended_domain_non_vacuous` | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Theorem 1.2 (`thm:main_thm_informal`, `main.tex:351-358`) | `Papers.arxiv_2402_00267.main_thm_informal` | Unconditional existential separation statement | `∃ H ⊆ PMF AmbientSample, ∃ c > 0`, `H` is properly learnable with `O(1)` samples to TV `≤ c` (prob `≥ 0.9`) yet not learnable by any finite-sample `(ε, δ)`-DP mechanism (`ε ∈ [0, 1]`, `n * δ ≤ 1 / 8`) | `trapdoorClassUnion`, `iidProduct`, `IsHammingDP`, `tvDistPMF` | Exact existential statement matching Theorem 1.2 and answering Question 1.1 negatively; verified jointly non-vacuous | `FAITHFUL` |
