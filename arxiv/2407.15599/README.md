# Online String Attractors (`arXiv:2407.15599`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization of Philip Whittington, *"Online String Attractors"*
(`arXiv:2407.15599`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *Online String Attractors*
- **Author(s)**: Philip Whittington
- **Copyright**: Copyright © 2024 Philip Whittington (`\Copyright{Philip Whittington}`)
- **Source**: https://arxiv.org/abs/2407.15599 (`arXiv:2407.15599v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All definitions, lemmas, and theorems in `main.tex` are formalized
inside `namespace Papers.arxiv_2407_15599` and exported via `Papers/arxiv_2407_15599.lean`.
Cited background results used in the paper's proofs—including kernel word properties of Fibonacci
words, the `O(log n)` upper bound for Lempel–Ziv relative to string attractor size, and the
Fredricksen–Maiorana Lyndon-word construction of de Bruijn sequences—are proved directly in Lean 4
under standard Lean axioms.

One minor closed-form length discrepancy in Lemma `lemma:SFproperties` Part 1 (`main.tex:748`)
was identified during formalization, witnessed by a counterexample theorem, and replaced by the
exact length identity without affecting any downstream bound or limit (see
[Formalization Notes](#formalization-notes)).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2407_15599.lean` | Root entry point re-exporting all submodules. |
| `Papers/arxiv_2407_15599/Defs.lean` | Subwords, occurrences, `k`-attractors, string attractors, sharp `k`-attractors, minimum attractor sizes `γ*`, online algorithms, competitiveness, and Lemma `lemma:RelSubCom`. |
| `Papers/arxiv_2407_15599/Lazy.lean` | Computable `Lazy` algorithm for `k`-attractors, string attractors, and sharp `k`-attractors, invariants, validity, prefix consistency, and alphabet-map invariance. |
| `Papers/arxiv_2407_15599/OnlineAndLZ.lean` | Theorem `theorem:greedy` (pointwise and competitive optimality of `Lazy`), self-referencing novel Lempel–Ziv factorization, Theorem `theorem:lzonline`, and Theorem `theorem:strcomp` (`O(log n)`-competitiveness). |
| `Papers/arxiv_2407_15599/FibonacciWords.lean` | Fibonacci words `F_m`, kernel words `K_m` (Definition `definition:kernel`), Lemmas `lemma:propkernels`, `lemma:fibpalindrome`, `lemma:fibmarking`, Theorem `theorem:fibcost`, and the Section 4.3 `Ω(log n)` Lempel–Ziv lower bound. |
| `Papers/arxiv_2407_15599/ThueMorseWords.lean` | Thue–Morse words `G_m`, Lemma `lemma:tmfirstapp`, and Theorem `theorem:tmcost` (`2m - 2` markings for `m ≥ 3`). |
| `Papers/arxiv_2407_15599/ScopeUpper.lean` | Unmarked gaps, Lemma `lemma:kgap`, and Lemma `lemma:onlineupper` (strict `k`-competitiveness of `Lazy` for `k`-attractors and sharp `k`-attractors). |
| `Papers/arxiv_2407_15599/SpoonFeedingDefs.lean` | Spoon-feeding substrings `W(l)` (Definition `def:sfsubstringsdef`), Lemma `lemma:sfnumber`, strings `sf(l, k)` and `SF(k)`, Parts 1 & 3 of Lemmas `lemma:sffproperties` and `lemma:SFproperties`, and `SFWord_literal_length_counterexample`. |
| `Papers/arxiv_2407_15599/SpoonFeeding.lean` | Part 2 of Lemmas `lemma:sffproperties` and `lemma:SFproperties`, plus sharp `k`-attractor lower bounds on `sf(k, k)` for `k = 2` and `k ≥ 3`. |
| `Papers/arxiv_2407_15599/LyndonWords.lean` | Circular subwords, de Bruijn sequences (Definition `definition:dB`), necklaces, Lyndon words, unique Lyndon roots, and Lyndon word length-sum identity `∑ |v| = σ^k`. |
| `Papers/arxiv_2407_15599/LyndonDeBruijnFin.lean` | Fredricksen–Maiorana proof that `lyndonDeBruijn (Fin σ) k` is a de Bruijn sequence of order `k` (`σ ≥ 2, k ≥ 2`). |
| `Papers/arxiv_2407_15599/LyndonDeBruijn.lean` | Order-isomorphism transfer of Lemma `lemma:dBLyndon` to arbitrary finite linearly ordered alphabets and circular unfoldings `unfoldedDeBruijn` (`dB(k, Σ)`) and `revUnfoldedDeBruijn` (`dB'(k, Σ)`). |
| `Papers/arxiv_2407_15599/DeBruijnAttractors.lean` | Equidistant markings, sharp `k`-attractor optimality of `dB(k, Σ)`, chained de Bruijn attractors (Lemma `lemma:chainDeBruijn`), and optimal `p`-attractors of `dB'(p, Σ)` for prime `p` (Section 5.2 Theorem). |
| `Papers/arxiv_2407_15599/ScopeLower.lean` | Spoon-feeding framework, Lemmas `lemma:onlinelower` and `lemma:onlinesharplower`, Section 5 tight `k`-competitiveness headline theorem (and sharp counterpart), and concrete non-vacuity witnesses. |

## Formalization Notes

### Length formula in Lemma `lemma:SFproperties` Part 1 (`main.tex:748`, `arXiv:2407.15599`)

In `main.tex` (line 748), Lemma `lemma:SFproperties` Part 1 states
that for `k ≥ 3`, the length of `SF(k) = ∏_{l=2}^k sf(l, k)` is

```
|SF(k)| = (3k - 2)σ^k - (3k - 1)σ^{k-1} - kσ^2 + (2k + 1)σ.
```

By definition (`main.tex:704-705`), the `l = 2` prefix `sf(2, k) = ∏_{w₁ w₂ ∈ W(2)} w₁^k w₂^k`
encodes each of the `|W(2)| = σ(σ - 1)` distinct ordered pairs `w₁ ≠ w₂` with `2k` characters, so
`|sf(2, k)| = 2kσ(σ - 1) = 2kσ^2 - 2kσ`. In the proof at `main.tex:758`, the `l = 2` contribution
was entered as `kσ^2` instead of `2kσ(σ - 1)`, which shifted the `σ^2` and `σ` terms by
`-kσ^2 + 2kσ`. Substituting the exact value `2kσ(σ - 1)` into the telescoping sum yields the
simpler closed form

```
|SF(k)| = (3k - 2)σ^k - (3k - 1)σ^{k-1} + σ
```

valid for all `k ≥ 2` and all finite alphabets `Σ` of size `σ ≥ 2` (and in `ℤ` for all `σ ≥ 0`).

- **Counterexample theorem:** `Papers.arxiv_2407_15599.SFWord_literal_length_counterexample`
  (`Papers/arxiv_2407_15599/SpoonFeedingDefs.lean`) proves under standard Lean axioms that on the
  ternary alphabet `Σ = Fin 3` (`σ = 3`) with `k = 3`, `(SFWord (Fin 3) 3).length = 120`, whereas
  the literal expression `(3·3 - 2)·3^3 - (3·3 - 1)·3^2 - 3·3^2 + (2·3 + 1)·3` evaluates to `111`.
- **Repaired length theorems:** `Papers.arxiv_2407_15599.length_SFWord_int` (for all `k ≥ 2`
  and all finite linearly ordered `α`) and `Papers.arxiv_2407_15599.length_SFWord` (in `ℕ`, for
  `k ≥ 2` and `σ ≥ 2`).
- **Downstream impact:** None. Every downstream result in the paper (`lemma:SFproperties` Parts 2
  and 3, `lemma:onlinelower`, and the Section 5 headline theorem) depends only on the `Lazy` cost
  bound `σ^k - σ^{k-1}` and substring coverage of `SF(k)`, not on `|SF(k)|`.

## Source-to-Lean Correspondence

All declarations below live in `namespace Papers.arxiv_2407_15599`. Indexing in Lean uses
0-based indices (`0 ≤ i < T.length`) in place of the paper's 1-based convention (`1 ≤ i ≤ n`);
for example, the Fibonacci markings `{1, 2} ∪ {f_m - 1 | m ≥ 3}` appear as
`{0, 1} ∪ {Nat.fib (j + 2) - 2 | 3 ≤ j ≤ m}` (with `F_0 = a, F_1 = ab, |F_m| = Nat.fib (m + 2)`).

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Def. `k`-attractor, string attractor, sharp `k`-attractor (`123-133`) | `IsKAttractor`, `IsStringAttractor`, `IsSharpKAttractor`, `minKAttractorSize`, `minStringAttractorSize`, `minSharpKAttractorSize` | `Defs.lean` |
| Def. Lempel–Ziv factorization (`165-183`) | `HasEarlierOccurrence`, `IsSelfRefNovelLZ`, `lazyStringPhrases` | `OnlineAndLZ.lean` |
| Def. Online `k`-attractor problem & competitiveness (`210-238`) | `OnlineAttractorAlg`, `IsValidKAttractor`, `IsValidStringAttractor`, `IsValidSharpKAttractor`, `IsCompetitiveK`, `IsStrictlyCompetitiveK`, `IsCompetitiveSharpK`, `IsStrictlyCompetitiveSharpK`, `lazyKAlg`, `lazyStringAlg`, `lazySharpKAlg` | `Defs.lean`, `Lazy.lean` |
| Theorem `theorem:greedy` (`240-253`) | `card_lazyKAttractor_le_of_isValidKAttractor`, `isCompetitiveK_lazyKAlg_of_isValid`, `isStrictlyCompetitiveK_lazyKAlg_of_isValid`, `exists_strictly_higher_cost_of_ne_lazyK`, `card_lazyStringAttractor_le_of_isValidStringAttractor`, `exists_strictly_higher_cost_of_ne_lazyString`, `card_lazySharpKAttractor_le_of_isValidSharpKAttractor`, `isCompetitiveSharpK_lazySharpKAlg_of_isValid`, `exists_strictly_higher_cost_of_ne_lazySharpK` | `OnlineAndLZ.lean` |
| Theorem `theorem:lzonline` (`262-269`) | `isSelfRefNovelLZ_lazyStringPhrases`, `isSelfRefNovelLZ_unique`, `card_lazyStringAttractor_le_of_isSelfRefNovelLZ` | `OnlineAndLZ.lean` |
| Def. `definition:kernel` (`346-350`) | `fibWord`, `fibMorph`, `deltaLetter`, `kernelWord` | `FibonacciWords.lean` |
| Lemma `lemma:propkernels` (`357-364`) | `palindrome_kernelWord`, `kernelWord_occurs_in_fibWord`, `not_kernelWord_infix_fibWord_of_gt`, `kernelWord_unique_occurrence_in_fibWord` | `FibonacciWords.lean` |
| Lemma `lemma:fibpalindrome` (`366-371`) | `palindrome_fibWord_prefix` | `FibonacciWords.lean` |
| Lemma `lemma:fibmarking` (`376-395`) | `fibWord_second_to_last_mem_lazy` | `FibonacciWords.lean` |
| Theorem `theorem:fibcost` (`397-405`) | `lazyStringAttractor_fibWord`, `card_lazyStringAttractor_fibWord`, `minStringAttractorSize_fibWord` | `FibonacciWords.lean` |
| Lemma `lemma:tmfirstapp` (`443-484`) | `tmMorph_first_occurrence` | `ThueMorseWords.lean` |
| Theorem `theorem:tmcost` (`486-520`) | `card_lazyStringAttractor_thueMorseWord` | `ThueMorseWords.lean` |
| Theorem `theorem:strcomp` (`529-531`) | `card_lazyStringAttractor_le_log_div_opt`, `card_lazyStringAttractor_le_log`, `card_lazyStringAttractor_le_real_log` | `OnlineAndLZ.lean` |
| Theorem (Sec. 4.3, LZ `Ω(log n)` lower bound, `537-539`) | `lz_approximation_lower_bound_log` | `FibonacciWords.lean` |
| Theorem (Sec. 5 headline, tight `k`-competitiveness, `562-564`) | `lazyKAlg_tight_competitiveness`, `isStrictlyCompetitiveK_lazyKAlg`, `not_isCompetitiveK_lazyKAlg`, `lazySharpKAlg_tight_competitiveness` | `ScopeUpper.lean`, `ScopeLower.lean` |
| Lemma `lemma:RelSubCom` (`574-581`) | `card_distinctSubwords_le_mul_card_of_isSharpKAttractor`, `ceil_div_le_card_of_isSharpKAttractor`, `ceil_div_le_card_of_isKAttractor`, `natCeil_div_le_card_of_isKAttractor` | `Defs.lean` |
| Lemma `lemma:kgap` (`583-591`) | `HasUnmarkedGap`, `lazyKAttractor_eq_pred_of_not_hasUnmarkedGap` | `ScopeUpper.lean` |
| Lemma `lemma:onlineupper` (`593-632`) | `card_lazyKAttractor_le_mul_min`, `isStrictlyCompetitiveK_lazyKAlg`, `card_lazySharpKAttractor_le_mul_min`, `isStrictlyCompetitiveSharpK_lazySharpKAlg` | `ScopeUpper.lean` |
| Def. `def:sfsubstringsdef` (`671-675`) | `spoonFeedList`, `spoonFeedSet` | `SpoonFeedingDefs.lean` |
| Lemma `lemma:sfnumber` (`677-686`) | `length_spoonFeedList`, `card_spoonFeedSet`, `card_spoonFeedSet_int`, `length_spoonFeedList_two` | `SpoonFeedingDefs.lean` |
| Def. `sf(l, k)` and `SF(k)` (`697-706`) | `sfEncode`, `sfWord`, `SFWord` | `SpoonFeedingDefs.lean` |
| Lemma `lemma:sffproperties` (`708-736`) | `length_sfWord` (1), `card_lazyKAttractor_sfWord_ge` (2), `all_subwords_infix_sfWord` (3), `card_lazySharpKAttractor_sfWord_ge`, `card_lazySharpKAttractor_sfWord_two_ge` | `SpoonFeedingDefs.lean`, `SpoonFeeding.lean` |
| Lemma `lemma:SFproperties` (`745-780`) | `SFWord_literal_length_counterexample`, `length_SFWord_int`, `length_SFWord` (1, repaired), `card_lazyKAttractor_SFWord_ge` (2), `all_subwords_infix_SFWord` (3) | `SpoonFeedingDefs.lean`, `SpoonFeeding.lean` |
| Def. `definition:dB` (`795-797`) | `circularSubword`, `IsDeBruijnSeq` | `LyndonWords.lean` |
| Def. Lyndon words (`802-806`) | `IsNecklace`, `IsLyndon` | `LyndonWords.lean` |
| Lemma `lemma:dBLyndon` (`808-810`) | `lyndonWordsOfDiv`, `lyndonDeBruijn`, `isDeBruijnSeq_lyndonDeBruijn` | `LyndonWords.lean`, `LyndonDeBruijnFin.lean`, `LyndonDeBruijn.lean` |
| Lemma `lemma:chainDeBruijn` (`825-835`) | `unfoldedDeBruijn`, `chainDeBruijn`, `chainDeBruijnMarks`, `all_subwords_infix_chainDeBruijn`, `isKAttractor_chainDeBruijnMarks`, `card_chainDeBruijnMarks`, `minKAttractorSize_chainDeBruijn_le` | `LyndonDeBruijn.lean`, `DeBruijnAttractors.lean` |
| Theorem (Sec. 5.2, prime `dB'(p, Σ)` optimal `p`-attractor, `856-876`) | `revUnfoldedDeBruijn`, `isKAttractor_revUnfoldedDeBruijn_prime`, `minKAttractorSize_revUnfoldedDeBruijn_prime` | `LyndonWords.lean`, `LyndonDeBruijn.lean`, `DeBruijnAttractors.lean` |
| Lemma `lemma:onlinelower` (`884-900`) | `lowerBoundWord`, `tendsto_competitiveRatio_lowerBoundWord` | `ScopeLower.lean` |
| Lemma `lemma:onlinesharplower` (`904-917`) | `sharpLowerBoundWord`, `tendsto_competitiveRatio_sharpLowerBoundWord` | `ScopeLower.lean` |
