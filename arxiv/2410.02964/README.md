# A Simple Method for Secret-Key Generation Between Mobile Users Across Networks (`arXiv:2410.02964v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Yingbo Hua, *A Simple Method for Secret-Key Generation Between
Mobile Users Across Networks* (`arXiv:2410.02964v1`, DOI: `10.1016/j.sigpro.2024.109744`). Every
result is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero custom or megatheorem axioms, reusing `Mathlib`
(`PMF`, `Real.binEntropy`, `unitInterval`) and `CslibFrontier` (`Cslib.Probability.PMF.entropy`,
`conditionalEntropy`, `mutualInfo`, `condMutualInfo`, `coin`, `pi`, `conditionalSnd`).

## Source & Attribution

- **Title**: *A Simple Method for Secret-Key Generation Between Mobile Users Across Networks*
- **Author(s)**: Yingbo Hua
- **Copyright**: Copyright © 2024 Yingbo Hua (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.02964v1 (`arXiv:2410.02964v1`); DOI: https://doi.org/10.1016/j.sigpro.2024.109744
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2410_02964` and are re-exported by
`Papers/arxiv_2410_02964.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2410_02964/Defs.lean` | Cumulative XOR key bit `xorBits` (eq. (1)), binary erasure channel `erasureChannel` (eq. (6)), marginal `erasureMarginal` (eq. (7)), independent stream/key models (eq. (2)), file-level intercept model (Theorem 2), base-2 binary entropy `binEntropyBits`, and symmetric binary Markov chain `markovSource` (Section 3.4). |
| `Papers/arxiv_2410_02964/IndependentAAA.lean` | Theorem 1: additivity across `l`, closed-form `ε_{l,j} = 1 - ∏ (1 - μ_{l,i})` (eq. (3)), base case (eq. (8)), recurrence (eq. (9)), alternative-proof probability identity (`main.tex:152`), Properties 1–4 (with counterexample and sharp repairs for Property 3), Theorem 2, and non-degenerate intended-domain witness. |
| `Papers/arxiv_2410_02964/CapacityConnections.lean` | Section 3.1 stream equivocation capacity `H(𝒳_j \mid ℰ_j) = ∑ μ_i` (eq. (11)), optimality gap, and conservative-estimate comparison (`main.tex:201`); Section 3.2 Maurer lower and upper capacity bounds `l = u = ∑ μ_i` (`main.tex:219–226`); Section 3.3 abstract Wyner wiretap secrecy rate (`main.tex:234`). |
| `Papers/arxiv_2410_02964/MarkovCorrelation.lean` | Section 3.4 Markov-chain marginal uniformity and reversibility (`main.tex:246`), consistency with Section 2 at `α_i = 1/2`, `ε_1 = μ_1`, exact `j = 2` equivocation with counterexamples and sharp repairs for eq. (13) Row 4 / eq. (14) and the `j = 2` weak-correlation threshold (`main.tex:261–272`), exact eq. (15) conditional probabilities (`p(x_1, x_3)`, `p_a^*`, `p_b`, `p_c`, `p_d`, and uniform `K_3` at `(†, †, †)`), general closed-form `ε_3`, and independent/extreme specializations (`main.tex:338`). |
| `Papers/arxiv_2410_02964/MarkovThreshold.lean` | Section 3.4 stationary `j = 3` formula (eq. (17)), chain-rule identity `η(α) + h(p_c(α)) = 2 h(α)`, strict gain `ε_3 > ε_2` (unconditionally for `0 < μ < 1` and under `0 < μ < μ̂(α)`), and all four properties of `μ̂(α)` (`main.tex:350`): `μ̂(0) = 0`, `μ̂(1/2) = 1`, `μ̂(1 - α) = μ̂(α)`, and `deriv μ̂ α > 0` on `(0, 1/2)`. |

## Formalization Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Eq. (1) (`main.tex:48–51`) | `xorBits`, `xorBits_zero`, `xorBits_succ`, `xorBits_snoc` |
| Eq. (2) (`main.tex:60–63`) | `multiBitIndepEquivocation`, `fileKeyEquivocation` |
| Theorem 1, additivity & eq. (3) (`main.tex:66–71`) | `multiBitIndepEquivocation_eq_sum`, `singleBitEquivocation_eq`, `theorem1_multiBitIndepEquivocation` |
| Theorem 1 proof, eqs. (6), (7), (8), (9) (`main.tex:99–149`) | `erasureChannel_apply_none`, `erasureChannel_apply_some`, `erasureMarginal_apply_none_toReal`, `erasureMarginal_apply_some_toReal`, `singleBitEquivocation_one`, `singleBitEquivocation_succ` |
| Alternative proof of eq. (3) (`main.tex:152`) | `posterior_xorBits_of_exists_none`, `posterior_xorBits_of_forall_ne_none`, `singleBitEquivocation_eq_prob_exists_none` |
| Theorem 1, Items 1–4 (`main.tex:74–77`) | `theorem1_item1_step_monotone`, `theorem1_item1_monotone`, `theorem1_item2_perfect_secrecy`, `theorem1_item3_counterexample`, `theorem1_item3_tendsto_iff`, `theorem1_item3_tendsto_of_uniform_lower_bound`, `theorem1_item4_eq_zero_iff` |
| Theorem 2 & corollary (`main.tex:154–167`) | `theorem2_fileKeyEquivocation`, `theorem2_perfect_secrecy` |
| Section 3.1, eq. (11), optimality gap & example (`main.tex:188–201`) | `streamEquivocation_eq_sum_single`, `streamEquivocation_eq_sum`, `singleBitEquivocation_le_streamEquivocation`, `conservativeEstimate_lt_singleBitEquivocation` |
| Section 3.2, Maurer bounds `l = u = ∑ μ_i` (`main.tex:219–226`) | `maurerLowerBound_eq_sum_single`, `maurerLowerBound_eq`, `maurerUpperBound_eq_sum_single`, `maurerUpperBound_eq`, `maurer_bounds_eq` |
| Section 3.3, abstract Wyner secrecy rate (`main.tex:234`) | `wynerAbstractSecrecyRate_eq` |
| Section 3.4, Markov symmetry, reversibility & `ε_1 = μ_1` (`main.tex:246–249`) | `markovSource_marginal_uniform`, `markovSource_reversible`, `markovEquivocation_eq_indep_of_half`, `markovEquivocation_one` |
| Section 3.4, eqs. (13)–(14) & weak-correlation threshold (`main.tex:254–272`) | `markovKeyJoint2_cond_none_none`, `markovEquivocation_two`, `eq_epsilon_2_2_counterexample`, `markovEquivocation_two_le_indep`, `markovEquivocation_two_eq_indep_of_half`, `markovEquivocation_two_extreme`, `line272_weak_correlation_counterexample`, `markovEquivocation_two_gt_one_iff` |
| Section 3.4, eqs. (15)–(16) & general `ε_3` (`main.tex:275–338`) | `markovSource3_marginal_02`, `markovKeyJoint3_pa`, `markovKeyJoint3_pb`, `markovKeyJoint3_pc`, `markovKeyJoint3_pd`, `markovKeyJoint3_cond_all_none`, `markovEquivocation_three`, `markovEquivocation_three_indep`, `markovEquivocation_three_extreme` |
| Section 3.4, stationary `ε_3` (eq. (17)), `ε_3 > ε_2` & `μ̂(α)` (`main.tex:340–350`) | `markovPc_ge_half`, `markovEquivocation_three_stationary`, `markovEta_add_binEntropyBits_pc`, `markovEquivocation_three_gt_two`, `markovEquivocation_three_gt_paper_two_of_lt_muHat`, `markovEquivocation_three_gt_two_of_lt_muHat`, `muHat_zero`, `muHat_half`, `muHat_one_sub`, `deriv_muHat_pos`, `strictMonoOn_muHat` |

## Formalization Notes

Three statement discrepancies in `arXiv:2410.02964v1` (`main.tex`) were identified and resolved with
compiling counterexamples and sharp repairs under standard Lean axioms:

1. **Theorem 1, Item 3 (`main.tex:76`, `arXiv:2410.02964v1`)**: The statement claims that if
   `0 < μ_{l,i} < 1` for `i ∈ 𝒮 ⊂ {1, …, j}`, then `ε_{l,j} → 1` as `|𝒮| → ∞`. Without a
   divergence or uniform lower-bound condition on `μ_{l,i}`, the product `∏ (1 - μ_{l,i})` need not
   vanish: `theorem1_item3_counterexample` constructs `μ_i = 2^{-(i+2)} ∈ (0, 1)` for all `i ∈ ℕ`,
   for which `ε_j ≤ 1 / 2` for every `j` and `ε_j ↛ 1`. The sharp necessary-and-sufficient
   condition for `μ_i ∈ [0, 1)` is `¬ Summable μ` (`theorem1_item3_tendsto_iff`), and a uniform
   positive lower bound `μ_i ≥ δ > 0` on a growing set `𝒮` suffices
   (`theorem1_item3_tendsto_of_uniform_lower_bound`).

2. **Section 3.4, eq. (13) Row 4 & eq. (14) (`main.tex:261, 266`, `arXiv:2410.02964v1`)**:
   In eq. (13) Row 4 (`e_1 = †, e_2 = †`), the conditional distribution of `K_2 = X_1 ⊕ X_2` is
   listed as `(1/2, 1/2)`, producing an additive `+ μ_1 μ_2` term in eq. (14) (which
   also repeats `(1 - μ_2) μ_1` in place of `(1 - μ_1) μ_2`). Because `2` is even, the unconditional
   distribution of `K_2 = X_1 ⊕ X_2` under the Markov chain with stay probability `α_2` is
   `(α_2, 1 - α_2)` (`markovKeyJoint2_cond_none_none`), giving conditional entropy `h(α_2)` rather
   than `1` whenever `α_2 ≠ 1/2`. The exact conditional entropy is
   `ε_2 = (1 - (1 - μ_1)(1 - μ_2)) h(α_2)` (`markovEquivocation_two`), and
   `eq_epsilon_2_2_counterexample` demonstrates that at `μ_1 = μ_2 = 1/2`, `α_2 = 0`, the true
   equivocation is `ε_2 = 0` whereas both the printed and symmetrized eq. (14)
   expressions equal `1/4`. (By contrast, for odd length `j = 3`, global bit-flip symmetry keeps
   `K_3 = X_1 ⊕ X_2 ⊕ X_3` uniform at `(†, †, †)`, so eq. (15) and eq. (17) are
   exact.)

3. **Section 3.4, weak-correlation threshold for `ε_2 > ε_1` (`main.tex:272`, `arXiv:2410.02964v1`)**:
   Using the printed eq. (14), the paper states that `h(α_2) > 1/2` implies
   `ε_2 > ε_1` for `μ_1 = μ_2 < 1` (and that `ε_2 = μ_1 μ_2` for `α_2 ∈ {0, 1}`). Under the exact
   `ε_2 = (1 - (1 - μ_1)(1 - μ_2)) h(α_2)`, extreme correlation `α_2 ∈ {0, 1}` gives `ε_2 = 0`
   (`markovEquivocation_two_extreme`), and `line272_weak_correlation_counterexample` verifies that
   at `μ_1 = μ_2 = 1/2` and `α_2 = 1/8` one has `h(1/8) > 1/2` yet `ε_2 = (3/4) h(1/8) < 1/2 = ε_1`.
   The sharp threshold for `0 < μ < 1` is `ε_2 > ε_1 ↔ h(α_2) > 1 / (2 - μ)`
   (`markovEquivocation_two_gt_one_iff`). For `j = 3`, the exact inequality `ε_3 > ε_2` holds
   unconditionally for all `μ ∈ (0, 1)` and `α ∈ [0, 1]` (`markovEquivocation_three_gt_two`), and
   under `0 < μ < μ̂(α)` (`main.tex:345–349`) `ε_3` even strictly exceeds the paper's upper
   expression `2 μ (1 - μ) h(α) + μ²` (`markovEquivocation_three_gt_paper_two_of_lt_muHat`).
