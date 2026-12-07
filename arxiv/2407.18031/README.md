# $k$-Center Clustering in Distributed Models (`arXiv:2407.18031v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Leyla Biabani and Ami Paz, *"$k$-Center Clustering in Distributed Models"* (`arXiv:2407.18031v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across the `LOCAL`, `CONGEST`, and `CLIQUE` distributed computing models.

## Source & Attribution

- **Title**: *$k$-Center Clustering in Distributed Models*
- **Author(s)**: Leyla Biabani, Ami Paz
- **Copyright**: Copyright © 2024 Leyla Biabani, Ami Paz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.18031v1 (`arXiv:2407.18031v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

All declarations live inside `namespace Papers.arxiv_2407_18031` and build directly on upstream `Mathlib` and `CslibFrontier` carriers (`Cslib.Algorithms.Lean.KCenter`, `Cslib.Distributed.LocalGraph`, `Cslib.Communication`, `Cslib.BitString`):

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-2407.18031/Defs.lean` | Graph metrics (`graphDistReal`), eccentricity/diameter lemmas, bicriteria `$k$`-center approximation (`IsKCenterSolution`), unique IDs (`UniqueIdIn`, `UniqueIdBound`), and `LOCAL`/`CONGEST`/`CLIQUE` models (`CongestProtocol`, `RandCongestProtocol`, `PrivateRandCongestProtocol`, `CliqueProtocol`, `RandCliqueProtocol`). |
| `Papers/arxiv-2407.18031/LocalUpper.lean` | Section 3 Algorithm 1 (`localApproxProtocol`), diameter bound `D + 1 ≤ k * (2 * OPT + 1)`, and **Lemma 1** (`lemma_local_upper_bound`, `O(k / ε)`-round `((2 + ε) * k)`-approximation in `LOCAL`). |
| `Papers/arxiv-2407.18031/LocalLower.lean` | Section 3 cycle indistinguishability, rearrangement lower bound, **Theorem 1** (`theorem_local_lower_bound`, `theorem_local_lower_bound_broadcast`, `theorem_local_lower_bound_even`), and Case-1 parity counterexample witnesses. |
| `Papers/arxiv-2407.18031/CongestUpperDefs.lean` | Section 4 **Lemma 2** (`lemma_greedy_two_approx_general`, `lemma_greedy_two_approx`), `O(log M)`-bit message codec, Algorithm 2 (`congestApproxProtocol`), and Phase 1 BFS invariant. |
| `Papers/arxiv-2407.18031/CongestUpperPhase1.lean` | Phase 1 convergecast safety, exact eccentricity `D' = ecc(v_min)`, and `≤ 2 * D' + 2` round liveness (proof-only internal dependency of `CongestUpper`). |
| `Papers/arxiv-2407.18031/CongestUpper.lean` | Phase 1→2 synchronization, Phase 2 greedy Gonzalez iterations, and **Theorem 2** (`theorem_congest_upper_bound`). |
| `Papers/arxiv-2407.18031/CongestLowerGraph.lean` | Section 5 graphs `G_{x,y}` (`abboudGraph`) and `G^k_{x,y}` (`gkxyGraph`), **Claim 1** (`claim_Gxy`), **Lemma 3** (`lemma_disjoint_four_three`), **Claim 2** (`claim_lb_one_in_each_copy`), and post-simulation soundness (`gkxy_disjoint_of_no_common_a`). |
| `Papers/arxiv-2407.18031/CongestLower.lean` | Alice/Bob-local port numbering (`gkxyPortNumbering`), cut simulation (`simCongestToComm`), **Theorem 4** (`theorem_congest_lower_bound_k`, `_private`, `_det`), and **Theorem 3** (`theorem_congest_lower_bound_one`, `_private`, `_det`). |
| `Papers/arxiv-2407.18031/CliqueModel.lean` | Section 6 **Lemma 4** (`lemma_greedy_two_alpha_approx`), Algorithm 3 Phase 2 (`cliqueGreedyProtocol`), **Theorem 5** (`theorem_clique_reduction_det`, `theorem_clique_reduction_rand`, `theorem_clique_alg`), unconditional deterministic `(n + k)`-round exact weighted APSP + `2`-approximation (`theorem_clique_weighted_two_approx_unconditional`), and non-vacuity witness (`clique_weighted_nonvacuity_witness`). |
| `Papers/arxiv-2407.18031.lean` | Package umbrella re-exporting all public modules. |

## Claim-by-Claim Mapping

| Source item (`main.tex`) | Lean declaration(s) in `namespace Papers.arxiv_2407_18031` | Notes |
| :--- | :--- | :--- |
| Section 3, **Lemma 1** (L277–325) & Algorithm 1 (`alg:local`, L283–296) | `localApproxProtocol`, `diam_add_one_le_k_mul_two_opt_add_one`, `lemma_local_upper_bound` | Deterministic `((2 + ε) * k)`-approximation in `2 * ⌈(2 + 4 / ε) * k⌉ + 1` rounds (`O(k / ε)`, at most `15 * k / ε` for `0 < ε ≤ 1`) in `LOCAL`. |
| Section 3, **Theorem 1** (`thm:lower:bound:local`, L343–426) | `theorem_local_lower_bound`, `theorem_local_lower_bound_broadcast`, `theorem_local_lower_bound_even`, `theorem_local_lb_cycle_counterexample`, `theorem_local_lb_all_graphs_counterexample` | Sharp unconditional bound with denominator `n + k - 1`, exact literal denominator `n + k` under even gap parity, and compiling witnesses for the odd-parity floor discrepancy (see Formalization Notes). |
| Section 4, **Lemma 2** (`lem:greedy:2approx`, L473–476) | `lemma_greedy_two_approx_general`, `lemma_greedy_two_approx` | `2`-approximation of farthest-first greedy selection, directly leveraging `Cslib.Algorithms.Lean.KCenter.IsFarthestFirst`. |
| Section 4, Algorithm 2 (`alg:congest`, L434–446) & **Theorem 2** (`thm:congest:alg`, L483–488) | `congestMsgWidth`, `congestApproxProtocol`, `theorem_congest_upper_bound` | Self-terminating `O(log M)`-bit `CONGEST` protocol with `B = 3 + 4 * ⌈log₂(M + 2)⌉`, running in `≤ 4 * k * D + 2` rounds (`≤ 6 * k * D` for `D ≥ 1`) with no prior knowledge of `D` or `n`. |
| Section 5, **Claim 1** (`claim:Gxy`, L544–555) | `abboudGraph`, `claim_Gxy` | Eccentricity `≥ 4` outside `A` and `dist(a^i, u) ≤ 3` for `u ∉ {b^i, c_B}`. |
| Section 5, **Lemma 3** (`lem:disjoint:4:3`, L561–578) | `lemma_disjoint_four_three` | `optRadius (abboudGraph x y).dist 1 = if disjointness x y then 4 else 3`. |
| Section 5, **Theorem 3** (`thm:lb-for-1-cntr`, L580–625) | `simCongestToComm`, `theorem_congest_lower_bound_one`, `theorem_congest_lower_bound_one_private`, `theorem_congest_lower_bound_one_det` | `Ω(n / (B * log n))` (`Ω(n / log^2 n)` for `B = O(log n)`) lower bound for `< 4/3`-approx `$1$`-center on diameter-`≤ 14` graphs (public-coin randomized, private-coin randomized, and deterministic), via `Cslib.Communication.PublicCoin.le_mul_ecomplexityFun_disjointness_add`. |
| Section 5, **Claim 2** (`cliam:lb:1in:each:copy`, L634–644) | `gkxyGraph`, `claim_lb_one_in_each_copy` | Any `< 3/2`-approx `$k$`-center solution on `G^k_{x,y}` avoids `w^2` and places exactly one center in each copy. |
| Section 5, **Theorem 4** (L646–688) | `theorem_congest_lower_bound_k_param`, `theorem_congest_lower_bound_k`, `theorem_congest_lower_bound_k_private`, `theorem_congest_lower_bound_k_det` | `Ω(n / (k^2 * B * log n))` (`Ω(n / (k^2 * log^2 n))` for `B = O(log n)`) lower bound for `< 4/3`-approx `$k$`-center on diameter-`≤ 14` graphs for all `k ≥ 1` and `n ≥ 1 + 18 * k`. |
| Section 6, **Lemma 4** (`lem:greedy:2+eps`, L732–746) | `IsOneSidedApspApprox`, `lemma_greedy_two_alpha_approx` | `(2 * α)`-approximation of farthest-first traversal under any one-sided multiplicative `α`-approximation (`α ≥ 1`) of distances. |
| Section 6, Algorithm 3 (`alg:clique`, L710–722) & **Theorem 5** (`thm:clique:alg`, L753–775) | `cliqueGreedyProtocol`, `cliqueGreedyProtocol_correct`, `theorem_clique_reduction_det`, `theorem_clique_reduction_rand`, `theorem_clique_alg`, `exactWeightedApspCliqueProtocol`, `theorem_clique_weighted_two_approx_unconditional`, `clique_weighted_nonvacuity_witness` | Executable `k`-round `O(log M + log Dmax)`-bit Phase 2 `CLIQUE` protocol, exact `T + k` deterministic and randomized reductions across all five approximation regimes of Theorem 5, plus an unconditional deterministic `(n + k)`-round exact weighted APSP + `2`-approximation in `CLIQUE`. |

## Formalization Notes

### 1. Theorem 1 (`thm:lower:bound:local`, `main.tex:343–426`, `arXiv:2407.18031`)

In the proof of Theorem 1 (`main.tex:406`), after rearranging the cycle `C_n` (`n = m + 3 ≥ 3`) so that all selected centers lie in a contiguous block of length `(k' - 1) * (2 * t + 1)`, the distance from the midpoint of the complementary arc of length `L = n - (k' - 1) * (2 * t + 1)` to its nearest center is `⌊L / 2⌋` rather than `L / 2` when `L` is odd. Dropping the floor `⌊L / 2⌋ ≥ (L - 1) / 2` causes the literal formula `k - (k^2 + k * (β * k - 1) * (2 * t + 1)) / (n + k) ≤ α` (`main.tex:346`) to fail on odd-length complementary arcs.

* **Compiling counterexample witnesses (standard Lean axioms)**:
  * `Papers.arxiv_2407_18031.theorem_local_lb_cycle_counterexample` exhibits `t = 0`, `k = 3`, `β = 1`, `n = 5` (satisfying `2 * β * k * t = 0 < 5`) on `C_5`: `zeroRoundThresholdProtocol 3` outputs `3` centers and achieves `α = 1`, strictly below the literal Theorem 1 bound `3 - (3^2 + 3 * (1 * 3 - 1) * 1) / (5 + 3) = 9 / 8`.
  * `Papers.arxiv_2407_18031.theorem_local_lb_all_graphs_counterexample` exhibits `t = 0`, `k = 2`, `β = 2`, `n = 4` (satisfying `2 * β * k * t = 0 < 4`) across every connected `4`-vertex graph: `zeroRoundThresholdProtocol 4` selects all `4 = β * k` vertices in `0` rounds and achieves radius `0` (`α = 0`), strictly below the literal Theorem 1 bound `2 - (2^2 + 2 * (2 * 2 - 1) * 1) / (4 + 2) = 1 / 3`.
* **Sharp repair & exact parity specialization**:
  * `Papers.arxiv_2407_18031.theorem_local_lower_bound` (and `theorem_local_lower_bound_broadcast`) proves the sharp unconditional lower bound with denominator `n + k - 1` for all `k ≥ 1`, `β ≥ 1`, `α ≥ 0`, `t ≥ 0`, and `n = m + 3 > 2 * β * k * t`:
    $$k - \frac{k^2 + k(\beta k - 1)(2t + 1)}{n + k - 1} \le \alpha.$$
  * `Papers.arxiv_2407_18031.theorem_local_lower_bound_even` recovers the paper's exact literal bound with denominator `n + k` under the even complementary-arc parity condition `2 ∣ (n - (⌊β * k⌋₊ - 1) * (2 * t + 1))`:
    $$k - \frac{k^2 + k(\beta k - 1)(2t + 1)}{n + k} \le \alpha.$$

## Scope & Modeling Notes

* **Section 4 diameter relation (`main.tex:456`)**: The prose writes `D' ≤ D < 2 D'`; note that equality `D = 2 D'` is achieved on `n = 1` (`D = D' = 0`) and on a `3`-vertex path centered at `v_min` (`D' = 1, D = 2`). The non-strict bound `D' ≤ D ≤ 2 D'` (`diam_le_two_mul_eccentricity`) suffices for Algorithm 2 and Theorem 2.
* **Section 5 bit-gadget notation (`main.tex:502, 511, 516, 524–525`)**: `F_S` and `T_S` are indexed by `Fin (Nat.clog 2 ℓ)` (`b = ⌈log₂ ℓ⌉` bit positions distinguishing any two indices in `Fin ℓ`, resolving the minor `0 ≤ h < ℓ` vs `0 ≤ h < b` typo in `main.tex:516, 525` and `⌊log₂ ℓ⌋` vs `⌈log₂ ℓ⌉` in `main.tex:511`), and the 4-node bridge `c_A - \bar{c}_A - \bar{c}_B - c_B` from `main.tex:502, 577, 610` and Figure 2 is included explicitly in `abboudGraph`.
* **Section 6 `CLIQUE` APSP subroutines (`thm:clique:alg`, `main.tex:753–792`)**: Theorem 5 plugs cited external `CLIQUE` APSP algorithms (`[Censor-HillelKK19]`, `[DoryP22]`, `[Censor-HillelDK21]`, `[ChechikZ22]`) into Phase 1 of Algorithm 3. To avoid axiomatizing external papers while faithfully capturing the paper's contribution, `theorem_clique_reduction_det`, `theorem_clique_reduction_rand`, and `theorem_clique_alg` formalize the exact executable `CliqueProtocol` / `RandCliqueProtocol` composition turning any `T`-round `α`-APSP protocol into a `(T + k)`-round `(2 * α)`-approximate `$k$`-center protocol across all five regimes of Theorem 5, and `theorem_clique_weighted_two_approx_unconditional` instantiates Phase 1 unconditionally via an explicit `n`-round deterministic weighted APSP `CLIQUE` protocol (`exactWeightedApspCliqueProtocol`). Note also that in `Table 1` (`main.tex:784–785`), the `Weighted?` labels (`No` / `Yes`) for the first two rows are swapped relative to Theorem 5's statement (`main.tex:758–760`: `O(n^{1/3} + k)` weighted, `O(n^{0.158} + k)` unweighted).

## Verification

Verified with zero `sorry`, zero warnings, and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:

- `lake build`
- `lake exe module-system Papers.arxiv_2407_18031`
- `lake exe axioms --module Papers.arxiv_2407_18031`
- `lake exe runLinter --no-build`
