# Deterministic Sub-exponential Algorithm for Discounted-sum Games with Unary Weights

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Ali Asadi, Krishnendu Chatterjee, Raimundo Saona, and Jakub Svoboda,
> *Deterministic Sub-exponential Algorithm for Discounted-sum Games with Unary Weights*,
> `arXiv:2405.02479` (2024).

All definitions, lemmas, propositions, theorems, corollaries, and examples from the compiled paper (`main.tex`) are proved in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms, including unconditional proofs of the three cited background theorems (Theorem 2.1 of Condon 1992, Theorem 3.1(2) of Hansen–Miltersen–Zwick 2013, and Theorems 4.1(1)–(2) and Lemma 4.8 of Borwein–Erdélyi–Kós 1999).

## Source & Attribution

- **Title**: *Deterministic Sub-exponential Algorithm for Discounted-sum Games with Unary Weights*
- **Author(s)**: Ali Asadi, Krishnendu Chatterjee, Raimundo Saona, Jakub Svoboda
- **Copyright**: Copyright © 2024 Ali Asadi, Krishnendu Chatterjee, Raimundo Saona, Jakub Svoboda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.02479 (`arXiv:2405.02479v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2405_02479` and are exported by the umbrella module `Papers/arxiv_2405_02479.lean`:

- `Papers/arxiv_2405_02479/PolynomialLowerBound.lean`: bounded integer polynomials (`IsCoeffBounded`), Equation (1), Lemmas 4.3–4.6, and Theorem 4.2(1) (sub-exponential root lower bound around `1`).
- `Papers/arxiv_2405_02479/PolynomialUpperBound.lean`: Lemmas 4.7–4.8 and Theorems 4.2(2)–4.2(3) (constructive quasi-polynomial and non-constructive sub-exponential root upper bounds around `1`).
- `Papers/arxiv_2405_02479/BorweinErdelyiKos.lean`: Theorem 4.1(1) (Borwein–Erdélyi–Kós 1999 fixed-order lower bound on `|1 - α|`).
- `Papers/arxiv_2405_02479/BorweinErdelyiKosUpper.lean`: Theorem 4.1(2) (Borwein–Erdélyi–Kós 1999 fixed-order upper bound on `|1 - α|`).
- `Papers/arxiv_2405_02479/TurnBasedGames.lean`: turn-based games, positional strategies, discounted-sum payoffs, Bellman operators, Theorem 2.1 (positional determinacy), and Section 5.1 lasso polynomial representations.
- `Papers/arxiv_2405_02479/StrategyIteration.lean`: Algorithm 1 (Strategy Iteration), Theorem 3.1(2) (Hansen–Miltersen–Zwick 2013 iteration bound), Lemma 5.3, Remark 5.4, Corollary 5.5, and Theorem 3.2 (Main Result: `n^{O(W^{1/4} √n)}` iterations).
- `Papers/arxiv_2405_02479/ValueIteration.lean`: Value Iteration convergence, ε-approximation, Theorem 3.1(1) for rational discount factors, and precision counterexample for binary discount factors.
- `Papers/arxiv_2405_02479/Examples.lean`: Examples 5.1–5.2 (Figures 2–3) and non-degenerate joint non-vacuity witnesses for the headline theorems.

## Main Results

Every compiled claim in `main.tex` maps to Lean declarations under `Papers.arxiv_2405_02479`:

| Paper Reference (`main.tex`) | Description | Lean Declaration(s) |
| :--- | :--- | :--- |
| Theorem 2.1 (`main.tex:427–434`) | Positional determinacy of discounted-sum TBGs (Condon 1992) | `TurnBasedGame.determinacy_of_tbgs`, `TurnBasedGame.exists_optimal_strategy₁`, `TurnBasedGame.exists_optimal_strategy₂` |
| Theorem 3.1(1) (`main.tex:480`) | Value Iteration bound (with binary-discount note; see Formalization Notes) | `TurnBasedGame.vi_eps_approx`, `TurnBasedGame.vi_exact_rational_discount`, `vi_binary_discount_counterexample` |
| Theorem 3.1(2) (`main.tex:481`) | Strategy Iteration bound `O((m / (1 - λ)) log(n / (1 - λ)))` (Hansen–Miltersen–Zwick 2013) | `TurnBasedGame.si_iteration_bound_hmz`, `TurnBasedGame.si_iteration_bound_card_one`, `TurnBasedGame.si_iteration_bound_zero_reward` |
| Theorem 3.2 (`main.tex:507–510`, `1249–1260`) | **Main Result**: SI solves `DiscVal` in `n^{O(W^{1/4} √n)}` iterations | `si_subexp_iteration_bound`, `TurnBasedGame.si_subexp_iteration_bound_explicit` |
| Theorem 4.1(1) (`main.tex:571–575`) | Fixed-order root lower bound `4^{k+1}(k+1)! / (N+1)^{k+2} - c₁ / N^{k+3}` (Borwein–Erdélyi–Kós 1999) | `borwein_erdelyi_kos_lower_bound` |
| Theorem 4.1(2) (`main.tex:576–580`) | Fixed-order root upper bound `2^{(k+1)(k+4)/2} / N^{k+2} + c₂ / N^{2k+3}` (Borwein–Erdélyi–Kós 1999) | `borwein_erdelyi_kos_upper_bound` |
| Theorem 4.2(1) (`main.tex:596–601`) | Sub-exponential root lower bound (with factorial-regime note; see Formalization Notes) | `subexp_root_lower_bound`, `subexp_root_lower_bound_factorial`, `subexp_root_lower_bound_factorial_counterexample` |
| Theorem 4.2(2) (`main.tex:603–608`) | Constructive quasi-polynomial root upper bound | `constructive_quasipoly_root_upper_bound`, `constructive_quasipoly_root_upper_bound_log2` |
| Theorem 4.2(3) (`main.tex:610–615`) | Non-constructive sub-exponential root upper bound | `nonconstructive_subexp_root_upper_bound` |
| Lemma 4.3 (`main.tex:627–633`) | Root lower bound given multiplicity `≤ k` at `1` (with `k ≤ N` note; see Formalization Notes) | `abs_one_sub_gt_of_rootMultiplicity_eq`, `abs_one_sub_gt_of_rootMultiplicity_le`, `abs_one_sub_gt_of_rootMultiplicity_le_min`, `root_bound_with_order_counterexample` |
| Equation (1) (`main.tex:640–643`) | Derivative bound `|P^{(j)}(1)| ≤ W (N + 1)^{j+1}` | `abs_eval_one_iterate_derivative_le`, `abs_eval_one_hasseDeriv_le` |
| Lemma 4.4 (`main.tex:680–683`) | Chebyshev polynomial identity `T_t(cos θ) = cos(t θ)` | `chebyshev_T_eval_cos` |
| Lemma 4.5 (`main.tex:701–707`) | Existence of Chebyshev test polynomial `F(0) > W ∑_{i=1}^N |F(i)|` | `exists_chebyshev_test_poly`, `exists_chebyshev_test_poly_ge` |
| Lemma 4.6 (`main.tex:748–754`) | Upper bound on multiplicity at `1`: `k ≤ ⌊(16/7) W^{1/4} √N⌋ + 4` | `rootMultiplicity_one_le`, `sum_coeff_mul_eval_eq_zero` |
| Lemma 4.7 (`main.tex:823–830`) | Root-lifting construction from high multiplicity at `1` | `exists_poly_root_close_to_one_of_rootMultiplicity` |
| Lemma 4.8 (`main.tex:958–964`) | Existence of `{-1, 0, +1}` polynomial with multiplicity `≥ ⌊√(N / log N)⌋` at `1` (BEK 1999 Thm. 2.7) | `exists_littlewood_high_rootMultiplicity` |
| Section 5.1 (`main.tex:1022–1034`) | Lasso rational representation `P(λ) / (1 - λ^c)` with degree `≤ n` and coefficients `≤ 3 W` | `TurnBasedGame.exists_lasso_poly_representation`, `TurnBasedGame.exists_bellman_step_poly_representation` |
| Example 5.1 (`main.tex:1036–1041`, Fig. 2) | 3-vertex turn-based game rational payoff `(1 + 3λ - 3λ²) / (1 - λ²)` | `example51_discountedPayoff` |
| Algorithm 1 (`main.tex:1076–1093`) | Strategy Iteration (`siStep`, `siIter`, `siTerminatesAt`, `siTermSteps`, `siOutput`) | `TurnBasedGame.si_terminates`, `TurnBasedGame.siOutput_isOptimal₁` |
| Example 5.2 (`main.tex:1102–1121`, Fig. 3) | 9-vertex two-cycle game payoff comparison around `λ = 1/2` | `example52_payoff_left`, `example52_payoff_right`, `example52_payoff_diff`, `example52_comparison` |
| Lemma 5.3 (`main.tex:1160–1170`) | Payoff ordering stability on `[λ₀, 1)` | `TurnBasedGame.ordering_of_strategy_profiles` |
| Remark 5.4 (`main.tex:1207–1209`) | Payoff equality stability on `[λ₀, 1)` | `TurnBasedGame.ordering_of_strategy_profiles_eq` |
| Corollary 5.5 (`main.tex:1214–1225`) | Equivalence of SI strategy sequences and output on `[λ₀, 1)` | `TurnBasedGame.equivalence_of_si_sequences`, `TurnBasedGame.siTermSteps_eq_of_ge_threshold`, `TurnBasedGame.siOutput_eq_of_ge_threshold` |
| Non-vacuity witnesses | Concrete non-degenerate intended-domain witnesses for headline theorems | `nonvacuity_two_player_game_witness`, `nonvacuity_polynomial_witness` |

## Formalization Notes

During formalization of `arXiv:2405.02479`, two boundary-regime discrepancies in intermediate/overview statements were identified, verified with compiling counterexamples under standard Lean axioms, and paired with sharp positive formulations. The paper's main result (Theorem 3.2) and its entire proof chain (Lemmas 4.4–4.6, Lemma 5.3, Corollary 5.5, Theorem 3.1(2)) are completely unaffected.

1. **Monotonicity regime in Lemma 4.3 (`main.tex:627–633`) and the factorial numerator in Theorem 4.2(1) (`main.tex:596–601`)**:
   - In Lemma 4.3 (`arXiv:2405.02479`, `main.tex:629–632`), the proof establishes the exact-multiplicity bound `|1 - α| > (m + 1)! / (2 W (N + 1)^{m + 2})` where `m` is the exact order of `1` as a root of `P`, and then passes from `m ≤ k` to `(k + 1)! / (2 W (N + 1)^{k + 2})`. The function `j ↦ (j + 1)! / (N + 1)^{j + 2}` is strictly decreasing on `0 ≤ j ≤ N`, but increases once `j > N` and diverges as `j → ∞`. Consequently, for `k > N`, the stated bound with `(k + 1)!` in the numerator does not hold in general.
   - Similarly, in Theorem 4.2(1) (`arXiv:2405.02479`, `main.tex:598–601`), substituting `k = ⌊(16/7) W^{1/4} √N⌋ + 4` directly into the factorial bound exceeds `N` when `N` is small relative to `W`, where the displayed RHS can exceed `1` (for instance, `P(x) = 10000 x - 9999` at `N = 1`, `W = 10000`, `α = 9999 / 10000`, where `⌊(16/7) W^{1/4} √N⌋ = 22` and `22! / (2 · 10000 · 2^{160/7 + 6}) > 1 > |1 - α|`).
   - **Formalized counterexamples (standard Lean axioms)**:
     - `Papers.arxiv_2405_02479.root_bound_with_order_counterexample` refutes the unrestricted `m ≤ k` factorial bound of Lemma 4.3 (`N = 1, W = 1, k = 10, P(x) = x, α = 0`).
     - `Papers.arxiv_2405_02479.subexp_root_lower_bound_factorial_counterexample` refutes the unrestricted factorial numerator of Theorem 4.2(1) (`N = 1, W = 10000, P(x) = 10000 x - 9999, α = 9999 / 10000`).
   - **Sharp repairs and downstream preservation**:
     - `Papers.arxiv_2405_02479.abs_one_sub_gt_of_rootMultiplicity_eq` proves Lemma 4.3 unconditionally for exact multiplicity `k = P.rootMultiplicity 1` (since `k ≤ N` automatically for `P ≠ 0`).
     - `Papers.arxiv_2405_02479.abs_one_sub_gt_of_rootMultiplicity_le` proves Lemma 4.3 for `P.rootMultiplicity 1 ≤ k` under the sharp regime condition `k ≤ N`, and `abs_one_sub_gt_of_rootMultiplicity_le_min` proves the unconditional bound with `min k N`.
     - `Papers.arxiv_2405_02479.subexp_root_lower_bound` proves Theorem 4.2(1) unconditionally for all `P ≠ 0`, `W ≥ 1` with unit numerator `1 / (2 W (N + 1)^{(16/7) W^{1/4} √N + 6})` — which is the exact form consumed in the proof of Lemma 5.3 (`main.tex:1189`) and Theorem 3.2 — and `subexp_root_lower_bound_factorial` proves the literal factorial numerator under the sharp asymptotic regime `⌊(16/7) W^{1/4} √N⌋ + 4 ≤ N`.

2. **Denominator/precision dependence for exact Value Iteration in Theorem 3.1(1) (`main.tex:480`)**:
   - In the overview summary Theorem 3.1(1) (`arXiv:2405.02479`, `main.tex:480`), Value Iteration is stated to solve `DiscVal` in `O(log(W)/(1 - λ) + n)` iterations (citing Zwick–Paterson 1996 and Bansal et al.). While `O((log(W) + log(1/ε)) / (1 - λ))` iterations always suffice for uniform `ε`-approximation of the game value (`TurnBasedGame.vi_eps_approx`), extracting an **exact** optimal strategy when `λ` is a binary-encoded rational close to a strategy-switching threshold requires iteration count growing with the bit-length/denominator `q` of `λ = p / q` (in particular, `O((n log q + log W) / (1 - λ))`, proved in `TurnBasedGame.vi_exact_rational_discount`), and cannot be bounded by any function of `(n, W, 1 / (1 - λ))` alone.
   - **Formalized counterexample (standard Lean axioms)**: `Papers.arxiv_2405_02479.vi_binary_discount_counterexample` constructs the 4-vertex all-player-1 game `viCounterexampleGame` (`W = 2`) where for every `K : ℕ`, choosing `λ = 1/2 + 2^{-(K + 3)} ∈ (1/2, 3/4)` (so `1 / (1 - λ) < 4` is uniformly bounded) causes the greedy strategy extracted after `k ≤ K` Value Iteration steps to be strictly suboptimal.

## Implementation Notes

- **Lemma 4.5 inequality direction (`main.tex:703` vs. `main.tex:731`)**: The displayed statement of Lemma 4.5 prints `k ≥ ⌊(16/7) W^{1/4} √N⌋ + 4`, whereas its proof (`main.tex:731`) constructs degree `4μ ≤ ⌊(16/7) W^{1/4} √N⌋ + 4` and Lemma 4.6 requires an upper bound on `deg F`. Both forms are proved in `PolynomialLowerBound.lean`: `exists_chebyshev_test_poly` (`≤`, used by Lemma 4.6) and `exists_chebyshev_test_poly_ge` (literal `≥`, obtained by shifting `μ` upward).
- **Figure 3 vertex labels (`main.tex:1133–1134`)**: The TikZ diagram for Example 5.2 displays the text label `d` on both `left_3` and `left_4` of the 9-vertex graph; `example52Game` in `Examples.lean` formalizes the intended 9 distinct vertices `Fin 9` matching the TikZ node graph and stated rational payoffs.
- **Tie breaking in Algorithm 1 (`main.tex:1212`, `1242`)**: As noted in the paper, Corollary 5.5 assumes deterministic discount-independent tie breaking in Bellman strategy extraction (`B_{G, λ}`). `StrategyIteration.lean` implements this concretely via `argmaxLeast` / `argminLeast` using `[LinearOrder V]`.
- **Logarithm base in Theorem 4.2(2)–(3)**: `PolynomialUpperBound.lean` proves Theorem 4.2(2) both with base-2 logarithm (`constructive_quasipoly_root_upper_bound_log2`, matching the binary construction) and with natural logarithm (`constructive_quasipoly_root_upper_bound`), and proves Theorem 4.2(3) with natural logarithm (`nonconstructive_subexp_root_upper_bound`).
