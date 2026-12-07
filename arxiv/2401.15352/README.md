# Randomized query composition and product distributions (`arXiv:2401.15352`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Swagato Sanyal, *"Randomized query composition and product
distributions"* (`arXiv:2401.15352v1`), proved unconditionally under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

Every compiled definition, fact, claim, observation, algorithm, lemma, theorem, and corollary in
`main.tex` is formalized in `namespace Papers.arxiv_2401_15352`
on top of canonical decision-tree, query-complexity, minimax, and NAND-tree foundations from
`Cslib`, `CslibFrontier`, and `Mathlib`. Two source-level edge cases discovered during
formalization (`cor:toth1` for arbitrary total relations under worst-case `R_{1/3}`, and the
unshifted recurrence `eq:finrel2` / `Q(0, 1) = Ω(1)` at depth `d = 1`) are accompanied by
compiling public counterexamples and sharp unconditional repairs (see
[Formalization Notes](#formalization-notes)).

## Modules

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2401_15352/Defs.lean) | Product distributions (`ProductDist`), subcubes (`IsSubcube`), sensitivity, influence, `D^prod_ε`, `R^prod_ε`, sabotage complexity (`RS_ε`, `RS_E`), relational query complexities, composition, and Yao minimax (`minimax_theorem`) |
| [Poincare.lean](Papers/arxiv_2401_15352/Poincare.lean) | Efron–Stein inequality (`ProductDist.variance_le_sum_coord_sq`) and product-distribution Poincaré inequality (`ProductDist.four_mul_boolVariance_le_totalInfluence`) |
| [NandUpper.lean](Papers/arxiv_2401_15352/NandUpper.lean) | Tree truncation, Markov bound `D^prod(g) ≤ 3 D̄^prod_0(g)`, and Algorithm H (`nandProductTree`) proving `D^prod(g_d) = O((α - δ)^d)` (`prodDistributionalComplexity_nandTree_le`) |
| [Sabotage.lean](Papers/arxiv_2401_15352/Sabotage.lean) | Sensitivity characterization (`lem:rs_and_sens_ip`), error reduction (`fact:error_red`), `RS(g) = Ω(s(g))` (`fact:RS>s`), `RS(g) ≤ 3 R(g)`, and `RS(g) = Θ(RS_E(g))` |
| [ProductComplexity.lean](Papers/arxiv_2401_15352/ProductComplexity.lean) | `D^prod_ε ≤ R^prod_ε` (`clm:rprod>=dprod`), two-part `RS`–`R^prod` bridge (`lem:main1`), `RS(g) = Θ̃(R^prod(g))` (`thm:th2`), `RS(g) = Ω̃(D^prod(g))` (`thm:th1`), and `R^prod` error reduction (`thm:th3`) |
| [Composition.lean](Papers/arxiv_2401_15352/Composition.lean) | Hard sabotage-pair minimax distribution, Ben-David–Kothari composition lower bounds (expected cost, error-gap worst case, and total functions via Chebyshev amplification), and sharp repaired forms of `cor:toth1` |
| [CompositionCounterexample.lean](Papers/arxiv_2401_15352/CompositionCounterexample.lean) | Public counterexample `cor_toth1_false_for_general_relations_worst_case` disproving worst-case `R_{1/3}` composition for general total relations |
| [NandLower.lean](Papers/arxiv_2401_15352/NandLower.lean) | Leaf-embedding lower bound `RS(g_d) = Ω(α^d)` (`lem:main22`), depth-1 counterexample `eq_finrel2_counterexample_depth_one` and `- 1/2` repair, Saks–Wigderson and Santha bounds, polynomial separation `D^prod(g_d) = O(RS(g_d)^{1 - Ω(1)})` (`thm:th4`), and non-vacuity witness |

## Statement Map

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2401_15352` | Notes |
| :--- | :--- | :--- |
| Theorem `thm:th1` (`main.tex:110-113`) | `prodDistributionalComplexity_le_sabotageComplexity_mul_log`, `prodDistributionalComplexity_div_log_le_sabotageComplexity` | `D^prod(g) / log(D^prod(g) + 2) ≤ 45 · RS(g)` |
| Corollary `cor:toth1` (`main.tex:117-120`) | `cor_toth1_false_for_general_relations_worst_case`, `cor_toth1_for_functions`, `cor_toth1_for_relations_expected`, `cor_toth1_for_relations_error_gap` | Disproved for worst-case `R_{1/3}` on general relations; sharp repairs proved for all functions, expected cost, and any error gap `ε < ε'` |
| Theorem `thm:th2` (`main.tex:124-131`) | `sabotageComplexity_le_three_mul_prodRandomizedComplexity`, `prodRandomizedComplexity_le_nine_mul_sabotageComplexity_mul_log`, `prodRandomizedComplexity_div_log_le_sabotageComplexity` | `RS(g) ≤ 3 R^prod(g)` and `R^prod(g) / log(R^prod(g) + 2) ≤ 45 · RS(g)` |
| Problem `qn:qn1` (`main.tex:138-141`) | Open research question | Not a theorem claim |
| Theorem `thm:th3` (`main.tex:143-147`) | `prodRandomizedComplexity_le_error_reduction_raw`, `prodRandomizedComplexity_error_reduction` | `R^prod(g) = O((1/ε) R^prod_{1/2 - ε}(g) log(R^prod_{1/2 - ε}(g)/ε + 2))` |
| Lemma `lem:main1` (`main.tex:152-159`) | `prodRandomizedComplexity_le_sabotageComplexity_mul_log_sensitivity`, `sabotageComplexity_le_prodRandomizedComplexity` | Exact explicit constants for both parts |
| Theorem `thm:th4` (`main.tex:162-165`) | `prodDistributionalComplexity_nandTree_le_rpow_sabotage`, `prodDistributionalComplexity_nandTree_le_rpow_randomized` | Explicit exponent `η = 1 - log β / log α > 0` |
| Lemma `lem:main21` (`main.tex:167-170`) | `prodDistributionalComplexityDefault_nandTree_le_six_mul_base_pow`, `prodDistributionalComplexity_nandTree_le` | `β = √((2/27)(17 + 7√7)) < α = (1 + √33)/4` |
| Lemma `lem:main22` (`main.tex:176-179`) | `expectedSabotageComplexity_nandTree_ge`, `sabotageComplexity_nandTree_ge`, `zeroErrorComplexity_nandTree_ge`, `randomizedComplexity_nandTree_ge`, `sabotageComplexity_nandTree_theta_randomized` | `RS(g_d) ≥ (2/21) α^d`, reproving Saks–Wigderson and Santha |
| Definition `def:subcube` (`main.tex:212-215`) | `IsSubcube`, `subcubeCodim`, `subcubeOfPartial`, `isSubcube_leafSubcube` | Subcubes and decision-tree leaf subcubes |
| Fact `fact:minimax` (`main.tex:233-236`) | `minimax_theorem`, `exists_hardest_distribution` | Recalls `Cslib.QueryComplexity.randomizedComplexity_eq_iSup_distributionalComplexity` |
| Lemma `lem:poincare` (`main.tex:252-255`) | `ProductDist.four_mul_boolVariance_le_totalInfluence` | Proved via Efron–Stein `ProductDist.variance_le_sum_coord_sq` |
| Claim `clm:rprod>=dprod` (`main.tex:270-274`) | `prodDistributionalComplexity_le_prodRandomizedComplexity` | Proved via optimal leaf relabeling `optimalRelabelAux` |
| Fact `fact:error_red` (`main.tex:282-285`) | `sabotageComplexity_pow_le`, `sabotageComplexity_error_reduction` | Independent repetition bound `RS_{ε'}(g) · ⌈log ε / log ε'⌉` |
| Fact `fact:RS>s` (`main.tex:287-290`) | `one_sub_mul_sensitivity_le_sabotageComplexity`, `two_mul_sensitivity_le_three_mul_sabotageComplexity` | `2 s(g) ≤ 3 RS(g)` |
| Lemma `lem:rs_and_sens_ip` (`main.tex:295-298`) | `sabotageComputes_iff_forall_sensitive_miss_le`, `sabotageComplexity_le_iff_exists_sensitive_hit` | Exact characterization on sensitive coordinates |
| Algorithm `algo:nand-distn` (`main.tex:400-416`) | `nandProductTree`, `nandProductTree_computes`, `distributionalCost_nandProductTree_le` | Recursive zero-error tree achieving expected cost `≤ 2 β^d` |
| Observation `obs:embed` (`main.tex:465-468`) | `expandBit`, `expandInput`, `nandTree_expandInput`, `obs_embed` | Leaf-expansion value preservation and active-child characterization |
| Non-vacuity witness | `nonvacuity_witness_nandTree_two` | Joint witness on `nandTree 2` (`4` leaves) |

## Formalization Notes

1. **Corollary `cor:toth1` for arbitrary total relations under worst-case depth (`main.tex:117-120`, `arXiv:2401.15352`)**:
   In Section 1, the paper defines decision trees and `R(f) := R_{1/3}(f)` for general total
   relations `f ⊆ {0,1}^n × S` (`main.tex:93-95`) and states Corollary `cor:toth1` as
   `R(f ∘ g^n) = Ω̃(R(f) · D^prod(g))` (`main.tex:117-120`), citing the composition theorem of
   Ben-David and Kothari (`RS` composition). For general relations under fixed-error worst-case
   depth `R_{1/3}`, error amplification does not apply without either widening the error parameter
   or switching to expected query cost. Specifically, for every constant `c > 0` and exponent `k`,
   the total relation `counterexampleRel n` (outputting a subset `s ⊆ {0,1}^n` of size
   `(2^n + 1)/3` omitting `z`) composed with `orFun m` satisfies `R_{1/3}(f) = 1`,
   `R_{1/3}(f ∘ g^n) ≤ 1`, and `D^prod(g) > m / 4` whenever `2^n > 2 n m + 1`. This is formalized
   under standard Lean axioms in
   `Papers.arxiv_2401_15352.cor_toth1_false_for_general_relations_worst_case`.

   We prove all three sharp repaired statements unconditionally in `Composition.lean`:
   - For every total function `f : (ι → Bool) → S` (with arbitrary output type `S`), error
     amplification `R_{1/6}(h) ≤ 49 R_{1/3}(h)` holds via Chebyshev's inequality, yielding
     `Papers.arxiv_2401_15352.cor_toth1_for_functions` (`R(f) · (D^prod(g) / log(D^prod(g) + 2)) ≤ 39690 · R(f ∘ g^n)`).
   - For every total relation `f : (ι → Bool) → S → Prop` under expected randomized query
     complexity `R̄_ε`, `Papers.arxiv_2401_15352.cor_toth1_for_relations_expected` holds with
     constant `135`.
   - For every total relation `f` under worst-case depth with any error gap `0 ≤ ε < ε'`,
     `Papers.arxiv_2401_15352.cor_toth1_for_relations_error_gap` proves
     `(ε' - ε) · R_{ε'}(f) · (D^prod(g) / log(D^prod(g) + 2)) ≤ 135 · R_ε(f ∘ g^n)`.

2. **Section 5 recurrence `eq:finrel2` and base case `Q(0, 1) = Ω(1)` (`main.tex:528-543, 577, 579`, `arXiv:2401.15352`)**:
   In the proof of Lemma `lem:main22`, Table 1 (`main.tex:528-543`) gives the ratio lower bound
   `F ≥ 2` for `b = 0, b' = 1`, leading to `Q(t + 1, 1) ≥ 2 Q(t, 0) + (1/2) Q(t, 1)`
   (`eq:finrel2`, `main.tex:577`) and the remark that `Q(0, 0), Q(0, 1), Q(1, 0), Q(1, 1)` are
   all `Ω(1)` (`main.tex:579`). However, at a leaf `i` where `x_i = 0` and `y_i = 1`, the sabotage
   run stops immediately upon querying the active child `u_i^{(b_i)}` (since `x'` and `y'` differ
   there), so the tree need not query the inactive sibling afterwards; in that case the local
   ratio is `3 / 2` rather than `2`. Moreover, at depth `d = 0` the unique hard pair is `(0, 1)`,
   so every zero-error tree satisfies `Q(0, 0) = 1` and `Q(0, 1) = 0`. For the standard optimal
   depth-1 NAND tree, `Q(1, 1) = 3 / 2 < 2 = 2 Q(0, 0) + (1/2) Q(0, 1)`. This is formalized
   under standard Lean axioms in
   `Papers.arxiv_2401_15352.eq_finrel2_counterexample_depth_one`.

   Because a sabotage run stops at the first distinguishing coordinate, at most one leaf `i` with
   `x_i = 0, y_i = 1` can be queried in any execution (`card_filter_ne_sabotageQueries_le_one`),
   yielding the universally valid shifted recurrence
   `Q(d + 1, 1) ≥ 2 Q(d, 0) + (1/2) Q(d, 1) - 1/2`
   (`Papers.arxiv_2401_15352.nandExpectedQ_succ_recurrence`). Solving with the same left
   eigenvector `(2/α, 1)` gives `(2/α) Q(d, 0) + Q(d, 1) ≥ (2/α - c) α^d + c` with
   `c = 1 / (2(α - 1)) < 2/α` (`Papers.arxiv_2401_15352.nandExpectedQ_eigen_lower`), which
   proves Lemma `lem:main22` (`RS(g_d) ≥ (2/21) α^d`), the Saks–Wigderson and Santha lower bounds,
   and Theorem `thm:th4` unconditionally.

3. **Variance identity factor in the proof of Lemma `lem:main1` (`main.tex:334`, `arXiv:2401.15352`)**:
   Line 334 of `main.tex` states `Var(X) = 4 Pr[X=0] Pr[X=1]` for a `{0, 1}`-valued random
   variable `X`, whereas `Var(X) = Pr[X=0] Pr[X=1]` (giving `min{Pr[X=0], Pr[X=1]} ≤ 2 Var(X)`).
   Lemma `lem:poincare` and Lemma `lem:main1` themselves hold as stated; our formal proof in
   `ProductComplexity.lean` uses `min_probEvent_le_two_mul_boolVariance` and
   `⌈(2 / ε) ln(2 s(g))⌉` repetitions to obtain explicit constant factors.

## Source & Attribution

- **Title:** *Randomized query composition and product distributions*
- **Author(s):** Swagato Sanyal
- **Copyright:** Copyright © 2024 Swagato Sanyal (retained under CC BY 4.0).
- **Source:** https://arxiv.org/abs/2401.15352 (`arXiv:2401.15352`)
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
