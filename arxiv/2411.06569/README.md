# Randomized Black-Box PIT for Small Depth +-Regular Non-commutative Circuits (`arXiv:2411.06569`)

Lean 4 (`v4.36.0`) formalization of G V Sumukha Bharadwaj and S Raja, *Randomized Black-Box PIT for Small Depth +-Regular Non-commutative Circuits* (`arXiv:2411.06569`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Randomized Black-Box PIT for Small Depth +-Regular Non-commutative Circuits*
- **Author(s)**: G V Sumukha Bharadwaj, S Raja
- **Copyright**: Copyright © 2024 G V Sumukha Bharadwaj, S Raja (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.06569 (`arXiv:2411.06569`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Summary

All well-posed definitions, upstream algebraic and automata-theoretic lemmas, and logically independent results of `arXiv:2411.06569` are formalized and proved in `Papers/arxiv_2411_06569/`. During formalization, two key lemmas of the paper (`Lemma gen-proj` and `Lemma lem-modp-counting`) were found to be false as stated over every field. Both lemmas are unconditionally disproved by explicit counterexamples satisfying all standing and local hypotheses of the paper, paired with joint non-vacuity witnesses on intended-domain objects (`Papers.arxiv_2411_06569.standing_hypotheses_nonvacuous`). Downstream results that depend strictly on these two refuted lemmas are omitted.

## Refuted Key Results

- **Lemma 4.1.1 (main.tex:681, label `gen-proj`, Appendix A main.tex:1122-1189, arXiv:2411.06569)** — disproved unconditionally over every field `K` (arbitrary characteristic) by `Papers.arxiv_2411_06569.refute_lemma_gen_proj`, `Papers.arxiv_2411_06569.refute_lemma_gen_proj_general`, and `Papers.arxiv_2411_06569.refute_lemma_gen_proj_large_factors`. The explicit depth-5 `+`-regular circuit `commutatorCircuit K k m` (`s = 19, D₁ = 32 ≥ s - 1, D₂ = 2` for `k = 5, m = 0`; `s = 27, D₁ = 64 > s, D₂ = 65 > s` for `k = 6, m = 6`) computes the nonzero commutator `f = (x₀ + x₁)^{2^k} (x₀^{2^k})^{2^m} - (x₀^{2^k})^{2^m} (x₀ + x₁)^{2^k} ≠ 0`, yet every subset projection `A_I` and `B_I` is independent of the `(s - 1)`-element subset `I ⊆ Fin D₁`. Consequently `Â = c_A · Ξ` and `B̂ = c_B · Ξ` commute in `K[Y ⊔ Z]⟨ξ⟩`, so the Step-1 structured polynomial `f̂` vanishes identically (and remains `0` under every scalar specialization of `Y ⊔ Z`).
- **Lemma 4.4.1 (main.tex:876, label `lem-modp-counting`, Appendix D main.tex:1430-1509, arXiv:2411.06569)** — disproved unconditionally over every field `K` by `Papers.arxiv_2411_06569.refute_lemma_modp_counting`, `Papers.arxiv_2411_06569.refute_lemma_modp_counting_from_step1`, and `Papers.arxiv_2411_06569.refute_lemma_modp_counting_case2_automaton`. First, on `commutatorCircuit K 4 0` (`s = 17, D₁ = 16 = s - 1, D₂ = 2`), `f ≠ 0`, `f̂ = 0`, and the Step-1 output `f' = f̂ + F = F` is nonzero, yet under every scalar specialization `σ : CommVar 2 17 → K`, every monomial in `f̃ = σ(f')` consists of a single `ξ`-pattern (`N = 1`), so Step 2 annihilates every support-preserving coefficient modification `f̃'`. Second, even when `f̂₁ ≠ 0`, `f̂₃^{(c)} ≠ 0`, `D₁ ≥ s`, `D₂ ≥ s + 3`, and every bad monomial has `N = D₂` (Appendix D Case 2, `main.tex:1474-1507`), the explicit cancelling triple `(m₀, -2 · m₁, +m₂)` (with `p₋^{(c)} p₊^{(c)} = (p₀^{(c)})^2` and counts of length-`D₁` patterns equal to `D₂`, `D₂ - 2`, and `D₂ - 4`) is scaled by the Case-2 modulo-`p` counting automaton to `D₂ · 1 + (D₂ - 2) · (-2) + (D₂ - 4) · 1 = 0` for every prime `p`.

Downstream results not formalized (depend on refuted Lemma 4.1.1 and Lemma 4.4.1): forward direction of Claim `fhat-spurious-non-zero` (`main.tex:739-742`; the backward direction `stepOne_output_zero`, support disjointness `stepOne_structured_spurious_disjoint`, and `stepOne_output_ne_zero_of_structured_ne_zero` are formalized in `StepOneStructured.lean`), Theorem (`main.tex:224-226`), Theorem `thm-depth-5` (`main.tex:413-416`), Theorem `thm-depth-5-proof` (`main.tex:891-895`), Theorem `f-to-powersum-d5` (`main.tex:930-934`), Theorem `main-thm` (`main.tex:960-963`), Theorem `f-to-ps-gend` (`main.tex:968-973`), and Theorem (`main.tex:1098-1100`).

## Formalization Notes

1. **Lemma 4.1.1 (`gen-proj`, `main.tex:681-687`, Appendix A `main.tex:1122-1189`, `arXiv:2411.06569`)**:
   In the Appendix A argument (`main.tex:1176-1186`), the commutative variables `Y ⊔ Z` are
   specialized to scalars inside the first factor `Q̂_{i,1}` while remaining free variables in the
   subsequent factors `Q̂_{i,2}, ..., Q̂_{i,D₂}`. When the same substitution is applied uniformly
   across all factors as required by the Step-1 automaton, `commutatorCircuit K k m` gives `f ≠ 0`
   with `f̂ = 0` identically (`Papers.arxiv_2411_06569.refute_lemma_gen_proj`,
   `Papers.arxiv_2411_06569.refute_lemma_gen_proj_general`, and
   `Papers.arxiv_2411_06569.refute_lemma_gen_proj_large_factors`).
2. **Lemma 4.4.1 (`lem-modp-counting`, `main.tex:876-880`, Appendix D `main.tex:1430-1509`, `arXiv:2411.06569`)**:
   In addition to the single-block collapse triggered by `commutatorCircuit K 4 0`
   (`Papers.arxiv_2411_06569.refute_lemma_modp_counting`,
   `Papers.arxiv_2411_06569.refute_lemma_modp_counting_from_step1`), the Appendix D Case-2
   argument (`main.tex:1487-1507`) treats the scalar multiplier of `RemainderNFA` on a sum of bad
   monomials as strictly smaller than `D₂` uniformly, whereas a linear combination of two bad
   monomials with `D₂ - 2` and `D₂ - 4` length-`D₁` blocks satisfies
   `D₂ · 1 + (D₂ - 2) · (-2) + (D₂ - 4) · 1 = 0` for every prime `p`
   (`Papers.arxiv_2411_06569.refute_lemma_modp_counting_case2_automaton`).
3. **Step-2 diagram (`Product_sparsification.pdf`, `main.tex:780-800`, `arXiv:2411.06569`)**:
   The diagram in `Product_sparsification.pdf` places a self-loop accepting all `ξ_i` (including
   `ξ₁`, indexed `ξ₀` in our `0`-based convention) on states `2, 4, ...`. That self-loop would
   merge adjacent `ξ`-patterns into a single commutative block with exponent `1` on `χ₀` instead
   of `2`; `Papers.arxiv_2411_06569.literal_fig_product_sparsification_selfloop_defect` directly
   proves the resulting monomial inequality `χ₀ ζ₀² ζ₁² ≠ χ₀² ζ₀² ζ₁²` (rather than executing a
   literal defective automaton object). Restricting the `Pos`-state self-loops to `r > 0` matches
   the prose (`main.tex:783, 1284`), restores exact block-boundary detection in
   `Papers.arxiv_2411_06569.stepTwoAutomaton`, and proves
   `Papers.arxiv_2411_06569.chi_signature_lemma`.
4. **Lemma `prime-lemma` (`main.tex:1426-1429`, `arXiv:2411.06569`)**:
   The bound `p ≤ 4.4 ln n` requires `n ≥ 2`, since `4.4 ln 1 = 0` leaves no prime `p ≤ 0`
   (`Papers.arxiv_2411_06569.prime_lemma_fails_at_one`). For all `n ≥ 2`, `prime_lemma` and
   `prop_modp_automaton` hold unconditionally.

## Conventions

- All indices (`Fin n`, `Fin s`, `Fin D₁`, `Fin D₂`) are `0`-based (`ξ₀, ..., ξ_{s-1}` corresponds to `ξ₁, ..., ξ_s`).
- In Lemma `chi signature lemma` (`main.tex:799`), the typographical slip `f̂'₁ = 0` is read as `f̂'₁ ≠ 0` matching the surrounding proof (`main.tex:800-805`).
- In Step 3 (`fig2`, `main.tex:1372-1394`), `stepThreeAutomaton` sets `accept := Finset.univ` (all `b * k` states) so that `ξ`-patterns with zero trailing exponents (`main.tex:422-424`) are accepted uniformly.
- Minor source index typos are normalized to match the proofs: `ℓ ∈ [N]` in Claim `obs-bad-mon` (`main.tex:608`), `ξ₂^{i₂}` in Definition `powersum-def` (`main.tex:420`), and `1 ≤ i ≤ K` in Lemma `composing-substitution-mat` (`main.tex:401`).

## Modules and Formalized Results

| Module | Key Declarations | Source Reference (`main.tex`) |
| :--- | :--- | :--- |
| `Defs.lean` | `NoncommArithCircuit`, `PlusRegularCircuit`, `MulLayer`, `SubstitutionNFA`, `kroneckerProduct`, `mixed_product_property`, `demillo_lipton_schwartz_zippel`, `orderedWord`, `IsOrderedPowerSum`, `XiPattern` | `154-220`, `342-395`, `418-439` |
| `MatrixComposition.lean` | `composing_substitution_matrices` | Lemma `composing-substitution-mat` (`398-405`, App. E) |
| `OrderedPowerSum.lean` | `isOrderedPowerSum_abelianize_ne_zero_iff`, `product_sparsification`, `linearForm_product_sparsification`, `stepThreeAutomaton`, `com_conversion`, `com_conversion_sum_prod` | Claim `ord-pow-sum-c-nc` (`426-433`), Lemma `poly-proj` (`766-775`, App. B), Lemma `com-conversion` (`826-837`, App. C) |
| `StepOneAutomaton.lean` | `stepOneAutomaton`, `stepOneAutomaton_evalWord`, `prop_m_rho_form`, `claim_obs_good_mon`, `claim_obs_bad_mon`, `xiPatterns_prod_injective`, `caseOne_xi_ne_caseTwo_xi`, `smallDegAutomaton`, `smallDeg_preserves_nonzero_and_abelianize`, `smallDeg_output_mul_of_isHomogeneous` | Sec. 3.1 (`445-610`, `700-721`), App. F.2 (`1712-1747`) |
| `StepOneBlockBijection.lean` | `xiWordOfSubset`, `subsetCommMonomial`, `polySubsetComm`, `stepOneFactorHat`, `isOrderedPowerSum_stepOneFactorHat`, `blockPathOfSubset`, `singleBlock_sum_eq_subset_sum` | Sec. 3.1 (`624-638`, `698-704`) |
| `StepOneStructured.lean` | `claim_f_hat_spurious`, `stepOne_output_zero`, `stepOne_structured_spurious_disjoint`, `stepOne_output_ne_zero_of_structured_ne_zero`, `claim_f_hat_form` | Claims `f-hat-form` (`627-634`), `f-hat-spurious` (`640-644`), `731-738` |
| `ModPAutomaton.lean` | `prime_lemma`, `prime_lemma_fails_at_one`, `modLengthDFA`, `prop_modp_automaton` | App. D.1 (`1421-1429`) |
| `StepTwoBase.lean` | `sparsifyProd_subset_mono`, `StepTwoState`, `card_stepTwoState`, `stepTwoAutomaton`, `chiExp`, `chiMonomial`, `chiExp_injective`, `stepTwoAutomaton_evalWord_xiPattern` | Remark 1 (`675`, `805`), Sec. 3.2 (`780-805`) |
| `StepTwoAutomaton.lean` | `stepTwoAutomaton_output_xiPatterns`, `chi_signature_lemma`, `literal_fig_product_sparsification_selfloop_defect` | Lemma `chi signature lemma` (`797-800`), `Product_sparsification.pdf` |
| `CommutatorRefutation.lean` | `commutatorCircuit`, `commutatorCircuit_ne_zero`, `positiveDepth5Circuit`, `refute_lemma_gen_proj_general`, `refute_lemma_gen_proj`, `refute_lemma_gen_proj_large_factors` | Refutation of Lemma `gen-proj` (`681-687`, App. A) |
| `Refutations.lean` | `refute_lemma_modp_counting`, `refute_lemma_modp_counting_from_step1`, `refute_lemma_modp_counting_case2_automaton`, `standing_hypotheses_nonvacuous` | Refutations of Lemma `lem-modp-counting` (`876-880`, App. D) & joint non-vacuity |
