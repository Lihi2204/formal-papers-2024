# Maximizing Nash Social Welfare in 2-Value Instances: A Simpler Proof for the Half-Integer Case (`arXiv:2411.06924`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kurt Mehlhorn's *"Maximizing Nash Social Welfare in 2-Value Instances: A Simpler Proof for the Half-Integer Case"* (`arXiv:2411.06924`). All 17 compiled claims (16 lemmas and 1 theorem) of `main.tex` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, including a full executable polynomial-time algorithm certified on native multitape Turing machines (`ComputableInPolyTime`) and one statement refinement (with a compiling counterexample and sharp repair) documented in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Maximizing Nash Social Welfare in 2-Value Instances: A Simpler Proof for the Half-Integer Case*
- **Author(s)**: Kurt Mehlhorn
- **Copyright**: Copyright © 2024 Kurt Mehlhorn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.06924 (`arXiv:2411.06924v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Lemma 15 (`parity matching`, `main.tex:975–980`, `arXiv:2411.06924`) — light-containing `A_1` hypothesis required for the forward direction:**
  In `main.tex:975–980`, Lemma `parity matching` is stated for an arbitrary allocation $A$ with bundle values in $\{x, x + \tfrac{1}{2}, x + 1\}$, without explicitly repeating the assumption that $A_1$ contains at least one bundle with a light good (which is stated separately in the proof of Lemma `running time` at `main.tex:1002`, after Phase 2b's light-creation step). When every bundle in $A_1$ is heavy-only, the "only-if" direction of the literal two-bullet statement does not hold: an allocation $A$ can be strictly suboptimal even though no heavy allocation $C^H$ and pair $\{i, j\} \subseteq A_0 \cup A_1$ satisfy both bullets of `main.tex:977–978`.
  - **Compiling counterexample (standard Lean axioms):** `Papers.arxiv_2411_06924.counterexample_parity_matching_literal` ([ParityReduction.lean](Papers/arxiv_2411_06924/ParityReduction.lean)) constructs a 4-agent, 18-good half-integer instance ($q = 1$, $s = 3/2$, $x = 5$) satisfying all standing hypotheses (`H.IsLexMin`, `I.IsGreedyLightExt H B hn`, `I.IsSmallBundleCandidate B hn A`, `I.smallAgents B hn = Finset.univ`, `0 < I.minDoubledVal B hn`, nonempty $A_0$ and $A_1$) where $A$ has doubled values $(12, 11, 10, 10)$ with $A_1 = \{0\}$ heavy-only, $A$ is strictly beaten by an allocation with doubled values $(11, 10, 11, 11)$, and no $(C^H, i, j)$ satisfies both bullets of `main.tex:977–978`.
  - **Sharp repair and downstream results:** Adding the exact hypothesis from `main.tex:1002` (`∃ k₁ ∈ I.smallAgents B hn, I.doubledVal A k₁ = I.minDoubledVal B hn + 2 ∧ 0 < I.ldeg A k₁`), both directions hold in full generality and are proved in `Papers.arxiv_2411_06924.lemma_parity_matching` ([ParityReduction.lean](Papers/arxiv_2411_06924/ParityReduction.lean)), together with the fixed-$(k_0, k_1)$ reduction `Papers.arxiv_2411_06924.lemma_parity_matching_fixed_k` matching `main.tex:1003–1009` (including Footnote 4's requirement that $k$'s heavy degree lie in $N_0$), the executable step correctness theorem `Papers.arxiv_2411_06924.phase2bParityStep_spec` ([Phase2bParity.lean](Papers/arxiv_2411_06924/Phase2bParity.lean)), and the end-to-end polynomial-time theorem `Papers.arxiv_2411_06924.lemma_running_time` ([PolyTime.lean](Papers/arxiv_2411_06924/PolyTime.lean)). Non-vacuity of the standing and repaired hypotheses on a non-degenerate instance with nonempty `largeAgents` and `smallAgents` is witnessed by `Papers.arxiv_2411_06924.witness_phase2b_parity_improvement` ([PolyTime.lean](Papers/arxiv_2411_06924/PolyTime.lean)).

## Claim-to-Theorem Mapping

All 17 compiled claims in `main.tex` (up to `\end{document}` at line 1022):

| # | Source claim (`main.tex`) | Lean declaration(s) (`namespace Papers.arxiv_2411_06924`) | Module | Notes |
| :---: | :--- | :--- | :--- | :--- |
| 1 | Lemma (`main.tex:733`): properties of $R_\ell \cup R'_\ell$ | `HeavyAlloc.lexMin_sets_properties` | [Defs.lean](Papers/arxiv_2411_06924/Defs.lean) | Exact 3-part characterization of $R_\ell \cup R'_\ell$ and upper closure $\bigcup_{\ell \ge k} (R_\ell \cup R'_\ell)$. |
| 2 | Lemma `x0` (`main.tex:775`) | `lemma_x0`, `isNSWOptimal_of_minDoubledVal_eq_zero` | [LargeBundles.lean](Papers/arxiv_2411_06924/LargeBundles.lean) | $x_O \le x + \tfrac{1}{2}$, $x + \tfrac{1}{2} \le k_0 s - 1$, and light-free bundles above $k_0 s$ in $O$. |
| 3 | Lemma `agree on heavy` (`main.tex:782`) | `lemma_agree_on_heavy` | [LargeBundles.lean](Papers/arxiv_2411_06924/LargeBundles.lean) | $A^H = O^H$ on $\bigcup_{\ell \ge k_0} (R_\ell \cup R'_\ell)$ and $\mathrm{hdeg}_O(v) \le k_0 - 1$ for $v \in N_s$. |
| 4 | Lemma (`main.tex:800`): agree on large bundles | `lemma_agree_on_large` | [LargeBundles.lean](Papers/arxiv_2411_06924/LargeBundles.lean) | $A$ and $O$ agree on $R_{k_0} \cup \bigcup_{h > k_0} (R_h \cup R'_h) = \text{largeAgents}$. |
| 5 | Lemma `less-more` (`main.tex:805`) | `lemma_less_more` | [MultisetBounds.lean](Papers/arxiv_2411_06924/MultisetBounds.lean) | Strict inequalities $|A_{1/2}| < |O_{1/2}|$ and $|O_1| < |A_1|$ when $A$ is suboptimal. |
| 6 | Lemma `max number of heavy` (`main.tex:827`) | `HalfIntInstance.maxHeavy`, `lemma_max_number_of_heavy` | [MultisetBounds.lean](Papers/arxiv_2411_06924/MultisetBounds.lean) | Exact closed form and 3-case relation among $r_0, r_{1/2}, r_1$ (explicitly guarding achievability of $2x, 2x+1$). |
| 7 | Lemma `global accounting` (`main.tex:842`) | `lemma_global_accounting`, `recombine_on_subset` | [Accounting.lean](Papers/arxiv_2411_06924/Accounting.lean) | Global and subset-restricted light-good recombination from feasible target values. |
| 8 | Lemma `simple observation` (`main.tex:845`) | `lemma_simple_observation` | [MultisetBounds.lean](Papers/arxiv_2411_06924/MultisetBounds.lean) | Moving a heavy good from $j$ to $i$ ($\mathrm{hdeg}(i) < \mathrm{hdeg}(j)$, $w_i \ne w_j$) with greedy lights preserves or improves NSW. |
| 9 | Lemma `xo` (`main.tex:853`) | `lemma_xo` | [SmallBundles.lean](Papers/arxiv_2411_06924/SmallBundles.lean) | $x - \tfrac{1}{2} \le x_O \le x + \tfrac{1}{2}$ and $w_O(i) \in [x - \tfrac{1}{2}, x + 1]$ for all $i \in N_s$. |
| 10 | Lemma `heavy-only x + 1` (`main.tex:876`) | `lemma_heavy_only_x_plus_one` | [SmallBundles.lean](Papers/arxiv_2411_06924/SmallBundles.lean) | Heavy-only $A_1$ bundles stay heavy-only in $O$; if all $A_1$ bundles are heavy-only then $A$ is optimal. |
| 11 | Lemma `lights in hinges` (`main.tex:903`) | `lemma_lights_in_hinges` | [WalksAndOptimality.lean](Papers/arxiv_2411_06924/WalksAndOptimality.lean) | Hinges lie in $O_{1/2}$; $A$-hinges hold $\ge 2s$ lights in $O$ and $O$-hinges hold $\ge 2s$ lights in $A$. |
| 12 | Lemma (`main.tex:917`): walk simplicity | `lemma_walk_is_simple_path`, `exists_hinge_cycle_elim` | [WalksAndOptimality.lean](Papers/arxiv_2411_06924/WalksAndOptimality.lean) | Walk simplicity for closest optimal $O$, paired with non-vacuous hinge-cycle elimination (`main.tex:918–919`). |
| 13 | Theorem (`main.tex:952`): $A$ is optimal | `theorem_algorithm_optimal` | [WalksAndOptimality.lean](Papers/arxiv_2411_06924/WalksAndOptimality.lean) | Every Phase 2 output $A$ achieves maximum Nash Social Welfare over all allocations. |
| 14 | Lemma `easy case` (`main.tex:963`) | `lemma_easy_case`, `lemma_easy_case_candidate` | [EasyAndLight.lean](Papers/arxiv_2411_06924/EasyAndLight.lean) | Optimality when either $A_0 = \emptyset$ or $A_1 = \emptyset$ (standalone and on $N_s$). |
| 15 | Lemma `create x + 1 containing a light` (`main.tex:969`) | `lemma_create_x_plus_one_light`, `lemma_create_x_plus_one_light_candidate` | [EasyAndLight.lean](Papers/arxiv_2411_06924/EasyAndLight.lean) | Existence of an augmenting alternating path from heavy-only $A_1$ to $A_0$ or $\{t \in A_{1/2} \mid \mathrm{ldeg}(t) > \lfloor s \rfloor\}$. |
| 16 | Lemma `parity matching` (`main.tex:975`) | `counterexample_parity_matching_literal`, `lemma_parity_matching`, `lemma_parity_matching_fixed_k` | [ParityReduction.lean](Papers/arxiv_2411_06924/ParityReduction.lean) | Counterexample for the literal unrestricted statement, sharp repair under light-containing $A_1$, and fixed-$(k_0, k_1)$ reduction. |
| 17 | Lemma `running time` (`main.tex:996`) | `computeOptimalSmallBundles_spec`, `computableInPolyTime_computeOptimalSmallBundles`, `computeNSWAllocation_isNSWOptimal`, `lemma_running_time` | [PolyTime.lean](Papers/arxiv_2411_06924/PolyTime.lean) | Executable algorithm and native multitape Turing machine `ComputableInPolyTime` certificates for both $N_s$ and full half-integer instances. |

## Non-Vacuity Witnesses

- `Papers.arxiv_2411_06924.witness_phase2b_parity_improvement` ([PolyTime.lean](Papers/arxiv_2411_06924/PolyTime.lean)): 4-agent, 11-good half-integer instance ($q = 1$, $s = 3/2$) with nonempty `largeAgents = {0}` and nonempty `smallAgents = {1, 2, 3}` where Phase 2a's greedy allocation $B$ is strictly suboptimal (doubled NSW product $2520$, `halfCount = 1`) and Phase 2b's parity-matching step produces the globally NSW-optimal allocation $O$ (doubled NSW product $2592$, `halfCount = 3`).
- `Papers.arxiv_2411_06924.witness_phase2b_heavy_only_improvement` ([PolyTime.lean](Papers/arxiv_2411_06924/PolyTime.lean)): 4-agent, 9-good half-integer instance ($q = 1$, $s = 3/2$) with nonempty `largeAgents = {0}` and nonempty `smallAgents = {1, 2, 3}` jointly inhabiting the heavy-only $A_1$ suboptimal small-bundle candidate regime.
- `Papers.arxiv_2411_06924.counterexample_parity_matching_literal` ([ParityReduction.lean](Papers/arxiv_2411_06924/ParityReduction.lean)): 4-agent, 18-good half-integer instance ($q = 1$, $s = 3/2$) witnessing the statement refinement for Lemma 15.

## Architecture & Upstream Reuse

- **Upstream Fair Division (`Cslib`)**: Built directly on `Cslib.GameTheory.FairDivision.Indivisible` (`BundleAllocation`, `BundleAllocation.ofAssignment`, `BundleAllocation.isComplete_ofAssignment`, `BundleAllocation.nashSocialWelfare`).
- **Upstream Complexity & Matching (`Cslib`, `CslibFrontier`)**: Uses `Cslib.Complexity.Graph.perfectMatching` (Edmonds' polynomial-time unweighted maximum/perfect matching solver) via Tutte's clique-gadget reduction in [ParityMatching.lean](Papers/arxiv_2411_06924/ParityMatching.lean), and certifies polynomial-time computability on native multitape Turing machines using `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.*` (`ComputableInPolyTime`, framed encodings `encNat`, `encUnary`, `encBool`, `encList`, `encOption`, `encPair`, and composition/iteration combinators).
- **Modules (`Papers/arxiv_2411_06924/`)**:
  1. [Defs.lean](Papers/arxiv_2411_06924/Defs.lean) — half-integer instances, heavy allocations, `R_ℓ`/`R'_ℓ`, greedy light extensions, and Phase 2 output specs.
  2. [Accounting.lean](Papers/arxiv_2411_06924/Accounting.lean) — Global Accounting of Light Goods and symmetric-difference transfer lemmas.
  3. [LargeBundles.lean](Papers/arxiv_2411_06924/LargeBundles.lean) — `lemma_x0`, `lemma_agree_on_heavy`, `lemma_agree_on_large`.
  4. [MultisetBounds.lean](Papers/arxiv_2411_06924/MultisetBounds.lean) — `lemma_less_more`, `lemma_max_number_of_heavy`, `lemma_simple_observation`.
  5. [SmallBundles.lean](Papers/arxiv_2411_06924/SmallBundles.lean) — `lemma_xo`, `lemma_heavy_only_x_plus_one`.
  6. [WalkDecomposition.lean](Papers/arxiv_2411_06924/WalkDecomposition.lean) — alternating-hinge walk decomposition of $A^H \oplus O^H$.
  7. [WalksAndOptimality.lean](Papers/arxiv_2411_06924/WalksAndOptimality.lean) — `lemma_lights_in_hinges`, `theorem_algorithm_optimal`, `lemma_walk_is_simple_path`, `exists_hinge_cycle_elim`.
  8. [EasyAndLight.lean](Papers/arxiv_2411_06924/EasyAndLight.lean) — `lemma_easy_case`, `lemma_create_x_plus_one_light`, and candidate versions.
  9. [ParityWalkFlip.lean](Papers/arxiv_2411_06924/ParityWalkFlip.lean) — walk-flip bridge for the parity-matching reduction.
  10. [ParityReduction.lean](Papers/arxiv_2411_06924/ParityReduction.lean) — `counterexample_parity_matching_literal`, `lemma_parity_matching`, `lemma_parity_matching_fixed_k`.
  11. [ParityMatching.lean](Papers/arxiv_2411_06924/ParityMatching.lean) — polynomial-time bipartite parity matching via Tutte's clique gadget.
  12. [RawInstance.lean](Papers/arxiv_2411_06924/RawInstance.lean) — bit-encoded `RawHalfIntInstance` and semantic bridge to `HalfIntInstance`.
  13. [RawBFS.lean](Papers/arxiv_2411_06924/RawBFS.lean) — executable BFS alternating-path search and augmentation.
  14. [Phase12aPolyTime.lean](Papers/arxiv_2411_06924/Phase12aPolyTime.lean) — executable Phases 1 and 2a and subset light recombination.
  15. [Phase2bLight.lean](Papers/arxiv_2411_06924/Phase2bLight.lean) — executable `maxHeavyRaw` and Phase 2b light-creation step.
  16. [Phase2bParity.lean](Papers/arxiv_2411_06924/Phase2bParity.lean) — executable Phase 2b parity-matching step.
  17. [PolyTime.lean](Papers/arxiv_2411_06924/PolyTime.lean) — `computeOptimalSmallBundles`, `computeNSWAllocation`, `lemma_running_time`, and non-vacuity witnesses.
