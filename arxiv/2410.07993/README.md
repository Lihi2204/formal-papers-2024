# Formalization of `arXiv:2410.07993`: Uniform Discrepancy Bound for Almost Colour-Balanced Perfect Matchings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lawrence Hollom, *"A uniform bound on almost colour-balanced perfect matchings in colour-balanced cliques"* (`arXiv:2410.07993`, `main.tex`, submitted 2024-10-10).

All definitions, intermediate constructions, lemmas, shared-carrier counterexamples, nonvacuity witnesses, and main theorems (`thm_warm_up_lt`, `thm_warm_up`, `thm_pardey`, `thm_main`, `thm_main_two_mul_n_mul_k`, and `pardeyRautenbach_uniform_at_k`) are proved under **Standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero allowlisted megatheorems, and zero `sorry` placeholders. The two open research questions in `sec:conclusion` (`main.tex:L513-536`, comparing local vs. global minima of `f` and asking for `H`-factor analogues) are open questions posed by the author rather than proved theorems, while `conj:pardey` (`main.tex:L67-77`) is formalized as `SimpleGraph.EdgeLabeling.PardeyRautenbachConjecture` (`PaperLib.Combinatorics.EdgeColoring.BalancedMatching`).

## Source & Attribution

- **Title**: *A uniform bound on almost colour-balanced perfect matchings in colour-balanced cliques*
- **Author(s)**: Lawrence Hollom
- **Copyright**: Copyright © 2024 Lawrence Hollom (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.07993 (`arXiv:2410.07993v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including `## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

### Shared Prerequisite Modules

- `PaperLib.Combinatorics.EdgeColoring.BalancedMatching`: canonical definitions on `SimpleGraph` and `SimpleGraph.EdgeLabeling` (`TopEdgeLabeling`, `IsColorBalanced`, `subgraphEdgeCount`, `matchingDiscrepancy`, `matchingEdgeWeight`, `matchingEdgeWeightSum`, `matchingWeightSqSum`, `PardeyRautenbachConjecture`) and concrete `[Nontrivial]` witnesses on $K_4$ and $K_6$.
- `PaperLib.Combinatorics.EdgeColoring.Factorization`: 1-factorization of complete graphs on an even number of vertices (`exists_isKFactorization_top_of_even_card`), supplying an initial perfect matching on $K_{2kn}$.
- `PaperLib.Optimization.IntegerProgramming.Basic`: Farkas feasibility duality (`Matrix.exists_mulVec_le_iff_not_exists_dual`).
- `TauCeti.Analysis.InnerProductSpace.Gram.Hadamard`: Gram determinant / Hadamard bound (`OrthonormalBasis.det_gram_eq_norm_det_sq`, `Matrix.re_det_gram_le_pow`).

### Paper Modules (`Papers.arxiv_2410_07993`)

- [`Papers/arxiv_2410_07993.lean`](Papers/arxiv_2410_07993/): umbrella module re-exporting all seven paper modules.
- [`Papers/arxiv_2410_07993/WarmUp.lean`](Papers/arxiv_2410_07993/WarmUp.lean): 2-edge swap (`swapMatching`, `swapMatching_edgeSet`), quadratic-weight decrease (`claim_swap_ineq`, `claim_swap`, `nonvacuity_claim_swap`), `HasNoContradictingSwap` minimizer existence (`exists_min_weightSqSum_perfectMatching`), strict and weak warm-up bounds (`thm_warm_up_lt`, `thm_warm_up`), and `thm_pardey` ($f(M) \le 3k\sqrt{kn\log(2k)}$).
- [`Papers/arxiv_2410_07993/Grouping.lean`](Papers/arxiv_2410_07993/Grouping.lean): antitone colour reindexing (`exists_antitone_reindex`), contiguous colour partitions (`ColorPartition`), setwise width and separation characterizations (`groupWidth_isGreatest_sub`, `isGreedyStable_iff_forall_natAbs_gt`), greedy merging (`ColorPartition.IsGreedyStable`, `exists_greedyColorPartition`), geometric width/gap estimates (`sum_pow_four_mul_lt`, `sum_groupWidth_lt`, `gap_gt_of_lt`), and the single-group uniform bound (`discrepancy_le_of_t_eq_one`).
- [`Papers/arxiv_2410_07993/ConeEngine.lean`](Papers/arxiv_2410_07993/ConeEngine.lean): integer-witness feasibility theorem `exists_mulVec_le_of_intWitness` combining Farkas duality, minimal-support Carathéodory pivots, Cramer's rule, and Hadamard's determinant inequality.
- [`Papers/arxiv_2410_07993/PartialOrder.lean`](Papers/arxiv_2410_07993/PartialOrder.lean): strict partial order `PairGt`, incomparability `PairIncomp`, equivalence closure `PairEquiv`, ordered bucket quotient (`quotPairGt`, `bucketCount`, `bucketOf`, `bucket`), bucket-count lower bound (`lem_s_is_big_ne`, `lem_s_is_big_card`), extremal bucket membership (`bucketOf_zero_zero`, `bucketOf_last_last`), and `obs_no_down_arrows`.
- [`Papers/arxiv_2410_07993/ConeApprox.lean`](Papers/arxiv_2410_07993/ConeApprox.lean): repaired real linear approximation (`exists_approx_weights`, `bucketOf_eq_add_eq`, `bucketOf_le_add_ge`), admissible count realization (`exists_colorBalanced_perfectMatching_with_counts`), nonvacuity witness (`nonvacuity_exists_approx_weights`), and shared-carrier counterexamples (`counterexample_literal_approx_iff_false`, `counterexample_literal_approx_iff_graph`).
- [`Papers/arxiv_2410_07993/SwapCounting.lean`](Papers/arxiv_2410_07993/SwapCounting.lean): matching partner involution (`matchingPartner`, `partnerEdge`), group transition counts (`yCount`, `pGroup`, `pCount`, `zDiff`, `xi`), partial and total sum identities (`sum_yCount_eq`, `sum_pCount_eq`, `sum_yCount_total_eq`, `sum_pCount_total_eq`, `sum_zDiff_eq_zero`, `sum_xi_eq_zero`), and bucket-prefix nonnegativity (`claim_positive_z_sums`).
- [`Papers/arxiv_2410_07993/MainTheorem.lean`](Papers/arxiv_2410_07993/MainTheorem.lean): normalized row-sum formula and strict monotonicity (`xi_div_groupSize_eq`, `xi_div_groupSize_strictMono`), weighted Chebyshev inequality (`phi_lt_zero`), discrete Abel summation (`claim_phi_nonneg`), single-group forcing (`greedyPartition_t_eq_one_of_no_contradicting_swap`), uniform bound `thm_main` ($f(M) \le 4^{k^2}$), `[Nontrivial]` nonvacuity witnesses (`witness_thm_main_k4`, `nonvacuity_thm_main_k6_obstruction`, `nonvacuity_thm_main_k8_four_colors`), and shared-carrier source-errata refutations (`xi_div_groupSize_ne_sub_three_of_pGroup_pos`, `counterexample_xi_div_groupSize_sub_three`, `counterexample_phi_proof_direction`).

## Main Theorems and Source Correspondence

| Source item (`main.tex`) | Lean declaration | Notes |
| :--- | :--- | :--- |
| `conj:pardey` (`main.tex:L67-77`) | `SimpleGraph.EdgeLabeling.PardeyRautenbachConjecture`, `pardeyRautenbach_uniform_at_k` | Open $\mathcal{O}(k^2)$ conjecture in `PaperLib` + uniform-in-$n$ resolution for every fixed $k \ge 1$ |
| `thm:pardey` (`main.tex:L81-87`) | `Papers.arxiv_2410_07993.thm_pardey` | Deduced directly from `thm_warm_up` for all $k \ge 1, n \ge 1$ |
| `thm:main`, `eq:target` (`main.tex:L91-98`) | `Papers.arxiv_2410_07993.thm_main`, `thm_main_two_mul_n_mul_k`, `pardeyRautenbach_uniform_at_k` | Proved uniformly for all $k \ge 1, n \ge 1$; witnessed on $K_4, K_6, K_8$ |
| `thm:warm-up` (`main.tex:L114-120`) | `Papers.arxiv_2410_07993.thm_warm_up_lt`, `thm_warm_up` | Proves both strict $< k\sqrt{2n}$ (`main.tex:L198`) and $\le k\sqrt{2n}$ |
| `claim:swap` (`main.tex:L148-152`) | `Papers.arxiv_2410_07993.swapMatching_edgeSet`, `claim_swap_ineq`, `claim_swap`, `nonvacuity_claim_swap` | Exact edge-set formula, quantitative quadratic decrease, and $K_6$ witness |
| `subsec:collecting-colours` (`main.tex:L223-269`) | `exists_antitone_reindex`, `groupWidth_isGreatest_sub`, `isGreedyStable_iff_forall_natAbs_gt`, `exists_greedyColorPartition`, `discrepancy_le_of_t_eq_one` | Exact setwise width/gap equivalences and $t = 1$ bound for all $k \ge 1, n \ge 1$ |
| `def:partial-order`, `lem:s-is-big`, `obs:no-down-arrows` (`main.tex:L277-321`) | `PairGt`, `PairIncomp`, `PairEquiv`, `bucketCount`, `lem_s_is_big_ne`, `lem_s_is_big_card`, `bucketOf_zero_zero`, `bucketOf_last_last`, `obs_no_down_arrows` | Full quotient linear order on pair classes and $s \ge 2t - 1$ |
| Lemma in `subsec:approximation-by-reals` (`main.tex:L329-332`) | `exists_approx_weights`, `bucketOf_eq_add_eq`, `bucketOf_le_add_ge`, `counterexample_literal_approx_iff_false`, `counterexample_literal_approx_iff_graph` | Sharp weak-order repair + shared-carrier & graph-level refutations of literal `↔` (see [Formalization Notes](#formalization-notes)) |
| `claim:positive-z-sums` (`main.tex:L423-429`) | `sum_yCount_eq`, `sum_pCount_eq`, `sum_zDiff_eq_zero`, `sum_xi_eq_zero`, `claim_positive_z_sums` | Exact swap-pair double counting and nonnegative bucket prefix sums |
| Claim $\phi \ge 0$ and contradiction (`main.tex:L458-498`) | `xi_div_groupSize_eq`, `xi_div_groupSize_strictMono`, `phi_lt_zero`, `claim_phi_nonneg`, `greedyPartition_t_eq_one_of_no_contradicting_swap`, `counterexample_xi_div_groupSize_sub_three`, `counterexample_phi_proof_direction` | Repaired $2kn - 1$ identity and discrete Abel summation (see [Formalization Notes](#formalization-notes)) |

## Verification

```bash
lake build
lake exe module-system 'Papers.arxiv_2410_07993'
lake exe axioms --module 'Papers.arxiv_2410_07993'
lake exe runLinter --no-build
```

## Formalization Notes

Every main result of `arXiv:2410.07993` (`thm:pardey`, `thm:warm-up`, and `thm:main`) holds in full generality for all $k \ge 1$ and $n \ge 1$ under Standard Lean axioms. During formalization, three intermediate statement/proof discrepancies in `Section 3` (`main.tex`) were identified, refuted on shared carriers via compiling `0-sorry` counterexamples, and repaired sharply.

### 1. Real Linear Approximation Biconditional and Spectral-Gap Argument (`subsec:approximation-by-reals`, `main.tex:L329-379`)

- **Compiled location**: Unlabelled Lemma in `subsec:approximation-by-reals` (`main.tex:L329-332`) and its proof (`main.tex:L353-372`).
- **Discrepancy**:
  1. The lemma asserts the biconditional $a_i + a_j = a_{i'} + a_{j'} \iff (i, j) \simeq (i', j')$. While the $(\Leftarrow)$ direction and weak monotonicity along $\succ$ ($(i, j) \succ (i', j') \implies a_{i'} + a_{j'} \le a_i + a_j$) hold, the $(\Rightarrow)$ direction fails even without requiring $a_1 > \dots > a_t$, and even when $m_i = m_i(M)$ are realized by an actual colour-balanced $5$-edge-colouring $c$ and perfect matching $M$ of $K_{2kn}$ with $f(M) > 4^{k^2}$. For $k = t = 5$, discrete singleton groups, and $m_x = m^{(0)}_x + (4 - x) D$ with $m^{(0)} = (4233, 3200, 2067, 1030, 0)$ (having $\sum_x m_x = 5(2106 + 2D)$), overlapping intervals force $(0, 4) \simeq (1, 3)$ and $(1, 2) \simeq (0, 3)$, so any assignment $a$ respecting $\simeq$ satisfies $a_2 + a_4 = a_3 + a_3$, yet $(2, 4) \succ (3, 3)$ and $(2, 4) \not\simeq (3, 3)$. The same obstruction shows that weak monotonicity $a_{i'} + a_{j'} \le a_i + a_j$ along $\succ$ is sharp and cannot be strengthened to strict $<$.
  2. In the proof (`main.tex:L353-372`), the row-constraint matrix $T$ need not be symmetric, so its nonzero eigenvalues need not govern $\lVert a - b\rVert_\infty$ under projection onto $\ker(T)$ (and $k > t$ at `main.tex:L371` fails when $t = k$).
- **Verified Lean counterexamples**: `Papers.arxiv_2410_07993.counterexample_literal_approx_iff_false` (at $D = 0$) and `Papers.arxiv_2410_07993.counterexample_literal_approx_iff_graph` (realized on a colour-balanced $5$-colouring and perfect matching of $K_{2kn}$ at $D = 4^{25}$ with $f(M) > 4^{5^2}$) in `Papers/arxiv_2410_07993/ConeApprox.lean`.
- **Sharp repair**: `Papers.arxiv_2410_07993.exists_approx_weights` (`ConeApprox.lean`) proves existence of strictly decreasing weights `a : Fin P.t → ℝ` satisfying `PairEquiv P m p q → a p.1 + a p.2 = a q.1 + a q.2` and `PairGt P m p q → a q.1 + a q.2 ≤ a p.1 + a p.2` via Farkas duality, minimal-support Carathéodory pivots, Cramer's rule, and Hadamard's determinant inequality (`Papers.arxiv_2410_07993.exists_mulVec_le_of_intWitness` in `ConeEngine.lean`). Weak monotonicity along $\succ$ is all that `subsec:contradiction` requires.

### 2. Coefficient in the Normalized Row-Sum Identity (`subsec:contradiction`, `main.tex:L461-462`)

- **Compiled location**: Display equation for $\xi_i / \lvert A_i\rvert$ (`main.tex:L461-462`).
- **Discrepancy**: Expanding
  $$\frac{1}{\lvert A_i\rvert}\bigl(\lvert A_i\rvert n(2nk - 1) - p_i - 2p_i(nk - 1)\bigr)$$
  gives $n(2kn - 1) - \frac{p_i}{\lvert A_i\rvert}(2kn - 1)$ because $-p_i - 2p_i(nk - 1) = -(2nk - 1)p_i$, rather than the printed $n(2kn - 1) - \frac{p_i}{\lvert A_i\rvert}(2kn - 3)$. Whenever $p_i > 0$, the printed expression differs from $\xi_i / \lvert A_i\rvert$ by $+2p_i / \lvert A_i\rvert > 0$, failing already on a rainbow perfect matching of a colour-balanced $4$-colouring of $K_8$ ($n = 1, k = 4$, satisfying `HasNoContradictingSwap`, antitone counts, and greedy stability).
- **Verified Lean counterexamples**: `Papers.arxiv_2410_07993.xi_div_groupSize_ne_sub_three_of_pGroup_pos` and `Papers.arxiv_2410_07993.counterexample_xi_div_groupSize_sub_three` (`Papers/arxiv_2410_07993/MainTheorem.lean`).
- **Sharp repair**: `Papers.arxiv_2410_07993.xi_div_groupSize_eq` (`MainTheorem.lean`) proves the exact identity with factor `2 * k * n - 1`, which is strictly positive for all $k \ge 1, n \ge 1$ and yields `Papers.arxiv_2410_07993.xi_div_groupSize_strictMono` for all $k \ge 2, n \ge 1$.

### 3. Reversed Inequality and Weight-Transfer Direction (`subsec:contradiction`, `main.tex:L489-494`)

- **Compiled location**: Proof of the claim $\phi \ge 0$ (`main.tex:L479-496`).
- **Discrepancy**: Under the bucket ordering $B_1 \succ B_2 \succ \dots \succ B_s$ and $a_1 > a_2 > \dots > a_t$, choosing $(i, j) \in B_q$ and $(i', j') \in B_r$ with $q \le r$ gives $a_i + a_j \ge a_{i'} + a_{j'}$ rather than $a_i + a_j \le a_{i'} + a_{j'}$. Correspondingly, preserving nonnegative bucket prefix sums starting from $z = 0$ transfers positive weight $\zeta > 0$ from $B_r$ to $B_q$ (not from $B_q$ to $B_r$). Performing the literal transfer from $(0, 0) \in B_0$ to $(3, 3) \in B_{s-1}$ on $k = 5, t = 4$ ($4 \le k, t < k$) with $m = (5000000, 5000000, 3500000, 2000000, 0)$ produces both a negative first bucket prefix sum and $\phi < 0$.
- **Verified Lean counterexample**: `Papers.arxiv_2410_07993.counterexample_phi_proof_direction` (`Papers/arxiv_2410_07993/MainTheorem.lean`).
- **Sharp repair**: Both sign reversals cancel out, so the claim $\phi \ge 0$ (`main.tex:L479-481`) holds as stated and is proved directly from antitone bucket weights and nonnegative bucket prefix sums via discrete Abel summation in `Papers.arxiv_2410_07993.claim_phi_nonneg` (`MainTheorem.lean`).

### 4. Standing Conventions and Edge-Case Generality

- In `sec:warm-up` (`main.tex:L172`), the average $\overline{w_M}(E \setminus M)$ has denominator $\lvert E \setminus M\rvert = 2nk(nk - 1)$, which vanishes when $n = k = 1$ ($K_2$, where $E = M$). `WarmUp.lean` clears denominators for $nk \ge 2$ and handles $nk = 1$ directly (`matchingDiscrepancy_eq_zero_of_card_one`), proving both `thm_warm_up_lt` ($f(M) < k\sqrt{2n}$) and `thm_warm_up` ($f(M) \le k\sqrt{2n}$) for all $n \ge 1, k \ge 1$.
- In `lem:s-is-big` (`main.tex:L310`), the intermediate display $< 2(4^{\ell k})$ does not hold when $\ell = 0$ and $r \ge 1$, whereas the target inequality $< 4^{(\ell+1)k}$ (`main.tex:L311`) holds for all $k \ge 2$ and $\ell \ge 0$ (`four_mul_sub_add_lt` in `PartialOrder.lean`), so `lem_s_is_big_card` holds for all $k \ge 2$.
- While `main.tex:L210` cites earlier literature for $k = 2, 3$ and assumes $k \ge 4$ in `sec:reduction`, the single-group forcing step and `exists_approx_weights` hold uniformly for all $k \ge 2$, and `thm_main` is proved self-containedly in Lean for all $k \ge 1$ and $n \ge 1$.
- Bucket and colour-group indices in Lean use `0`-based `Fin` types (`Fin k`, `Fin P.t`, `Fin (bucketCount P m)`) in bijection with the paper's `1`-based `[k]`, `[t]`, and `[s]`.
