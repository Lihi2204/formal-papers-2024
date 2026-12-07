# A Space Lower Bound for Approximate Membership with Duplicate Insertions or Deletions of Nonelements (`arXiv:2412.19249`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Aryan Agarwala and Guy Even, *"A Space Lower Bound for Approximate Membership with Duplicate Insertions or Deletions of Nonelements"* (`arXiv:2412.19249`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Space Lower Bound for Approximate Membership with Duplicate Insertions or Deletions of Nonelements*
- **Author(s)**: Aryan Agarwala, Guy Even
- **Copyright**: Copyright © 2024 Aryan Agarwala, Guy Even (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.19249 (`arXiv:2412.19249v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Main Results

All declarations live in `namespace Papers.arxiv_2412_19249` and reuse `Cslib.BitString`, `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.div_pow_le_choose`, `Nat.choose_le_exp_mul_div_pow`, and `Cslib.mul_logb_div_le_logb_choose`.

| Source item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Definitions 1–3 (`main.tex:198-234`) | `StaticFilter`, `StaticFilter.IsNStatic` | Static filter syntax, fixed-width `BitString space` states with `none` for `fail`, and N-static semantics |
| Definitions 4–6 (`main.tex:241-263`) | `Op`, `stepDataset`, `datasetAfter`, `IsDuplicateInsertion`, `IsDeletionOfNonelement`, `IsUNSeq`, `IsNoDupUNSeq`, `IsNoDelNonelemUNSeq` | Dataset evolution and operation-sequence classes |
| Definitions 7–9 (`main.tex:266-317`) | `DynamicFilter`, `DynamicFilter.IsValidOnSeqClass`, `DynamicFilter.IsDynamicFilter` | Dynamic filter model with shared randomness and stateful queries |
| Theorem 10 (`main.tex:335-345`) | `nStaticFilter_space_ineq` | `(1 - 1 / α - pFail) * C(u, n) ≤ 2 ^ space(F) * ∑_{k ≤ α n ε⁻} C(u, k)` |
| Claim 11 (`main.tex:412-439`) | `logb_choose_le_mul_add_exact`, `logb_choose_floor_le` | Exact `n * log₂(e / β^β)` form and explicit `β * log₂ C(u, n) + 2 * n` bound |
| Corollary 12 (`main.tex:443-452`) | `logb_choose_div_choose_ge` | `log₂ (C(u, n) / C(u, ⌊1 + n ε⁻⌋)) ≥ (1 - ε⁻ - 1 / n) * log₂ C(u, n) - 2 * n` |
| Corollary 13, Part 1 (`main.tex:457-465`) | `nStaticFilter_space_lower_bound` | `space(F) ≥ (1 - ε⁻ - 1 / n) * log₂ C(u, n) - 4 * n` (for `ε⁻ ≤ 1 - 1 / n`, incl. `ε⁻ = 0`) |
| Corollary 13, Part 2 (`main.tex:466-471`) | `coro_asymptotic_counterexample`, `nStaticFilter_space_asymptotic` | Counterexample at `u = 2n` and sharp asymptotic repair assuming `u / n → ∞` |
| Claim 15 (`main.tex:524-531`) | `reduceDupInsertToDelNonelem_isDynamicFilter`, `reduceDelNonelemToDupInsert_isDynamicFilter` | Mutual reductions between duplicate insertions and deletions of nonelements |
| Definition 16 & Claim 17 (`main.tex:549-566`) | `DynamicFilter.IsInsertWitnessBased`, `insertWitnessTransform_not_valid`, `DynamicFilter.IsReachWitnessBased`, `DynamicFilter.toReachWitnessBased_isValidOnSeqClass` | Counterexample to literal insertion-only transform and sharp reachability-witness repair |
| Lemma 18 (`main.tex:576-588`) | `sticky_false_positives`, `sticky_false_positives_of_isDynamicFilter`, `sticky_false_positives_of_insertWitnessBased` | Sticky false positives `Y(M(+S)) \ S ⊆ Y(M(+S, -S))` |
| Definition 19 & Lemma 20 (`main.tex:590-626`) | `DynamicFilter.toNStaticFilter`, `toNStaticFilter_isNStatic`, `toNStaticFilter_isNStatic_of_isDynamicFilter` | Reduction `σ(F) ∈ F_static(u, n, 2 n pFail, ε⁺)` with `space(σ(F)) = 2 * space(F)` |
| Theorem 14 (`main.tex:499-517`) | `dynamicFilter_space_lower_bound`, `dynamicFilter_space_lower_bound_noDupInsert`, `dynamicFilter_space_lower_bound_dupInsert`, `dynamicFilter_space_lower_bound_omega` | Main explicit lower bound `≥ (1/2)(1 - ε⁺ - 1/n) log₂ C(u, n) - 2n` and unconditional `Ω(log₂ C(u, n))` bound for `ε⁺ ≤ 1 - c` and all `u ≥ 2n` |
| Non-vacuity witnesses | `exactStaticFilter_isNStatic`, `exactDynamicFilter_isDynamicFilter`, `nonvacuity_staticLowerBound`, `nonvacuity_dynamicLowerBound` | Concrete non-degenerate `u = 8, n = 2` joint-hypothesis witnesses |

## Module Structure

- `Papers/arxiv_2412_19249/Defs.lean`: uniform/conditional probability over `Cslib.BitString`, N-static filter syntax and semantics, operation sequences, and dynamic filter syntax and semantics.
- `Papers/arxiv_2412_19249/BinomialBounds.lean`: Claim 11, Corollary 12, and auxiliary binomial inequalities.
- `Papers/arxiv_2412_19249/StaticLowerBound.lean`: Theorem 10 and Corollary 13 (explicit bound, counterexample at `u = 2n`, and sharp asymptotic repair under `u / n → ∞`).
- `Papers/arxiv_2412_19249/OperationReductions.lean`: ascending-order `+S` / `+S, -T` notation, failure union bounds, and Claim 15.
- `Papers/arxiv_2412_19249/DynamicReduction.lean`: Definition 16, Claim 17 (counterexample and reachability-witness repair), Lemma 18, Definition 19, and Lemma 20.
- `Papers/arxiv_2412_19249/DynamicLowerBound.lean`: Theorem 14 (explicit and asymptotic `Ω(log₂ C(u, n))` lower bounds).
- `Papers/arxiv_2412_19249/Witnesses.lean`: concrete non-degenerate exact bitvector filter witnesses.
- `Papers/arxiv_2412_19249.lean`: package root re-exporting all modules above.

## Formalization Notes

1. **Witness-based dynamic filter transformation (Definition 16 & Claim 17, `main.tex:549-565`, `arXiv:2412.19249`)**:
   - Literally, Definition 16 defines `x ∈ Y(F, r, M)` by requiring a dataset `S ⊆ [u]` of cardinality `|S| = n` with `x ∈ S` and `M(F, r, +S) = M` (reachable via insertion-only sequences of exact length `n`). Under that literal definition, transforming an arbitrary dynamic filter `F ∈ F_dynamic(u, n, pFail, ε⁺)` by replacing only its query output (Claim 17, `main.tex:562-565`) does not preserve completeness, because states reached with `|S| < n` or after a deletion need not coincide with any insertion-only state `M(F, r, +S)`.
   - `Papers.arxiv_2412_19249.insertWitnessTransform_not_valid` formally proves this for every `u ≥ 2` and `n ≥ 1` using an exact zero-error dynamic filter (`F ∈ F_dynamic(u, n, 0, 0)`) whose state records the current set together with a single bit marking whether any deletion has occurred; on `[init, insert 0, delete 1, query 0]`, the literal transform returns `false` for `0 ∈ {0}`.
   - **Sharp repair**: Defining witnesses via *reachable valid operation sequences* (`DynamicFilter.IsReachWitnessBased`: `M = fail`, or there exists a valid sequence `ops` reaching `M` with `x ∈ datasetAfter ops`) preserves all parameters (`pFail`, `ε⁺`, `space`) and completeness (`DynamicFilter.toReachWitnessBased_isValidOnSeqClass`), satisfies `Y(F*, r, some m) ⊆ Y(F, r, some m)` (`DynamicFilter.yesSet_toReachWitnessBased_subset`), and yields both Lemma 18 (`sticky_false_positives`) and Lemma 20 (`toNStaticFilter_isNStatic`) directly, completing the proof of Theorem 14. (We also prove that literal `IsInsertWitnessBased` filters still satisfy Lemma 18 and Lemma 20, in `sticky_false_positives_of_insertWitnessBased` and `toNStaticFilter_isNStatic_of_insertWitnessBased`.)

2. **Asymptotic clause of Corollary 13 (Eq. (6), `main.tex:466-471`, `arXiv:2412.19249`)**:
   - The second part of Corollary 13 states that under `ε⁻ < 1 - 1/n`, `u ≥ 2n`, `pFail ≤ 1 / (1 + n ε⁻) - 2⁻ⁿ`, and `ε⁻ = o(1)`, every N-static filter satisfies `space(F) ≥ (1 - o(1)) log₂ C(u, n)`. When `u = 2n`, however, `log₂ C(2n, n) = (2 - o(1)) n`, so the `-O(n)` term in Eq. (5) is not `o(log₂ C(u, n))` and the `(1 - o(1))` factor does not hold.
   - `Papers.arxiv_2412_19249.coro_asymptotic_counterexample` constructs, for every `n ≥ 4`, an explicit N-static filter `F ∈ F_static(2n, n, 1 - 2⁻ⁿ, 0)` (using a random cyclic window of `2^(n+1)` subsets of size `≤ n`) with `space(F) = n + 1`, giving `space(F) ≤ (3/4) log₂ C(2n, n)` for all `n ≥ 16` (asymptotically `1/2 · log₂ C(2n, n)`).
   - **Sharp repair**: `Papers.arxiv_2412_19249.nStaticFilter_space_asymptotic` proves the `(1 - o(1)) log₂ C(u, n)` lower bound under the additional regime `u / n → ∞` (equivalently `u = ω(n)`), where `n = o(log₂ C(u, n))`.
   - By contrast, the asymptotic `Ω(log₂ C(u, n))` conclusion in Theorem 14 (`main.tex:512-516`) **does** hold unconditionally for all `u ≥ 2n` without requiring `u / n → ∞`: `Papers.arxiv_2412_19249.dynamicFilter_space_lower_bound_omega` combines the reduction bound with an auxiliary linear counting bound (`dynamicFilter_space_linear_lower_bound`, following Carter et al.) to cancel the `-2n` additive loss.

3. **Additional clarifications & edge cases**:
   - **Fixed-width state encoding**: Non-failure states are modeled as fixed-width bit strings `Cslib.BitString space` (with `Option` distinguishing `fail`), matching the cardinality count `2^{space(F)}` in `main.tex:325,395` and the exact pair encoding `space(σ(F)) = 2 · space(F)` in `main.tex:613`.
   - **Boundary `ε⁻ = 0` in Corollary 13**: The source proof sets `α = 1 + 1 / (n ε⁻)` (`main.tex:474`), which is undefined at `ε⁻ = 0`. In `nStaticFilter_space_lower_bound`, we handle `ε⁻ = 0` separately by choosing `α = 2^(n + 1)` and also relax `ε⁻ < 1 - 1/n` to `ε⁻ ≤ 1 - 1/n` so it matches Theorem 14 (`main.tex:503`).
   - **Typographical notes in `main.tex`**: `main.tex:233` writes `S ⊆ [n]` where the surrounding prose (`main.tex:231`) means `S ⊆ [u]`, and `main.tex:460` writes `F_static(u, n, ε⁻, pFail)` with the last two arguments swapped relative to Definition 2 (`main.tex:220`). Both are formalized with their intended mathematical meaning.
