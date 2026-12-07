# Palindromic Periodicities (`arXiv:2402.05381v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Jamie Simpson's *Palindromic Periodicities* (`arXiv:2402.05381v2`, submitted `2024-02-07`, updated `2024-04-30`, `main.tex`). All results are proved in `namespace Papers.arxiv_2402_05381` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); no non-standard axioms or external unproved pillars are used.

Scope notes:
- Compiled scope covers Sections 1–3 of `main.tex` up to `\end{document}`. Section 4 (*Discussion*) contains research directions with no theorems, and trailing uncompiled draft text after `\end{document}` is outside the compiled paper scope.
- Several source statements and proof steps have missing hypotheses, reversed divisibility, formula typos, or inapplicable lemma citations; every statement-level discrepancy is witnessed by an explicit Lean counterexample and repaired in Lean, and proof-step gaps are resolved with self-contained proofs as documented in `## Formalization Notes`.

## Formalization Notes

The notes below record the compiled-source statement, proof, and typographical discrepancies encountered while formalizing Jamie Simpson's *Palindromic Periodicities* (`arXiv:2402.05381v2`, `main.tex`). Uncompiled draft material after `\end{document}` is outside the formalized scope.

---

### 1. Section 1, Equation (1.2): Missing Reversal in Reflected Factor Equality

- **Source statement**: For a palindrome factor with center $c$ and radius $r$ and $c - r \le i < j \le c + r$, Equation (1.2) states $w[i\dots j] = w[2c - j \dots 2c - i]$.
- **Note**: Reflecting a factor across the center of a palindrome reverses letter order, so $R(w[i\dots j]) = w[2c - j \dots 2c - i]$ rather than $w[i\dots j] = w[2c - j \dots 2c - i]$ whenever $w[i\dots j]$ is not itself a palindrome.
- **Lean witness & repair (`Preliminaries.lean`)**: `not_slice_eq_without_reverse_e1_5` exhibits `w = [0, 1, 2, 1, 0]` over `Fin 3` (`c = 3`, `i = 1`, `j = 2`), where `(w.drop 0).take 2 = [0, 1] ≠ [1, 0] = (w.drop 3).take 2`. The corrected identity `((w.drop i).take (j - i)).reverse = (w.drop (a + b - j)).take (j - i)` is proved in `reverse_slice_eq_of_palindrome_slice`.

---

### 2. Section 1, Alternative Definition: Omitted Full-Period Length Bound (or Distinct-Center Requirement)

- **Source statement**: Characterizes a palindromic periodicity $w$ with offset $r$ and half-period $h$ by requiring each position $r, r + h, \dots, r + \lfloor (n - r)/h \rfloor h$ to be the center of a palindromic prefix or suffix of $w$, and the sum of the lengths of the longest such prefix and the longest such suffix to be at least $|w|$.
- **Note**: Without explicitly requiring $|w| \ge 2h$ (or requiring the prefix and suffix to come from two distinct essential centers), a palindrome $w$ shorter than $2h$ whose center $(|w| + 1)/2$ coincides with $r$ has $w$ itself as both a palindromic prefix and a palindromic suffix centered at $r$, giving length sum $2|w| \ge |w|$ while $|w| < 2h$.
- **Lean witness & repairs (`Preliminaries.lean`)**: `alt_def_without_length_bound_counterexample` checks `w = [0, 1, 0]` over `Fin 2` with `twoR = 4`, `twoH = 4` ($r = 2, h = 2$), where `4` is the unique essential center in $[1, 2|w|]$, `w.length ≤ maxEssentialPrefLen w 4 4 + maxEssentialSuffLen w 4 4`, yet `¬ IsPalindromicPeriodicityWith w 4 4`. Both repairs are formalized: `isPalindromicPeriodicityWith_iff_alt` adds `twoH ≤ w.length`, and `isPalindromicPeriodicityWith_iff_alt_distinct` replaces `twoH ≤ w.length` with existence of two distinct essential centers $k_1 < k_2$ in $[1/2, |w| + 1/2]$ whose prefix and suffix lengths sum to at least $|w|$.

---

### 3. Section 2, Theorem 2.2: Missing Length Hypothesis $|u| \le |w|$

- **Source statement**: If $u$ is a finite word of length $n$, $v = R(u)$, and $w$ is a prefix of both $u' u^\omega$ and $v' v^\omega$ for suffixes $u'$ of $u$ and $v'$ of $v$, then $w$ is a palindromic periodicity with period $n$.
- **Note**: A palindromic periodicity of period $n$ must have length at least $n$ (`|ps| ≤ |w|`). When $|w| < n$, $w$ can still be a common prefix of $u' u^\omega$ and $v' v^\omega$ without being a palindromic periodicity of period $n$.
- **Lean witness & repair (`Creation.lean`)**: `theorem_2_2_short_counterexample` checks `u = [0, 1, 2, 0]`, `u' = v' = []`, `w = [0]`, where `IsPrefixOfSuffixPeriodic w u u' _` and `IsPrefixOfSuffixPeriodic w v v' _` hold yet `¬ IsPalindromicPeriodicityOfPeriod w 4`. Adding `u.length ≤ w.length` repairs the theorem in `isPalindromicPeriodicityWith_of_prefix_periodic_reverse` and `isPalindromicPeriodicityOfPeriod_of_prefix_periodic_reverse`.

---

### 4. Section 2, Corollary 2.5: Swapped Periods and Nested Length

- **Source statement**: For palindromes $w[1\dots n]$ (center $c_1 = (1 + n)/2$) and $w[k+1\dots k+l]$ (center $c_2 = k + (l+1)/2$) with $1 < k + 1 < k + l < n$ containing each other's centers:
  - `(a)` If $c_1 < c_2$, $w[k+1\dots n-k]$ is a palindromic periodicity with period $2(c_2 - c_1) = n - l - 2k$.
  - `(b)` If $c_2 < c_1$, $w[n+1-k-l\dots k+l]$ is a palindromic periodicity with period $2(c_1 - c_2) = 2k + l - n$.
- **Note**:
  1. The two period formulas (and corresponding slices) are swapped between `(a)` and `(b)`: $c_1 < c_2 \iff n < 2k + l$ gives positive period $2(c_2 - c_1) = 2k + l - n$ (making $n - l - 2k < 0$), whereas $c_2 < c_1 \iff 2k + l < n$ gives positive period $2(c_1 - c_2) = n - l - 2k$ (making $2k + l - n < 0$).
  2. In `(a)`, when $c_1 < c_2$, the nested palindrome $w[k+1\dots n-k]$ has length $n - 2k < l$, which can be strictly shorter than the union period $2k + l - n$; the symmetric nested factor $w[n+1-k-l\dots k+l]$ holds for $c_1 < c_2$, while $w[k+1\dots n-k]$ holds for $c_2 < c_1$.
- **Lean witness & repair (`Creation.lean`)**: `corollary_2_5_counterexamples` exhibits `w = [0, 1, 0, 1, 0, 1, 0]` (`n = 7`) with `(k = 3, l = 3)` in `(a)` (where `n - l - 2k < 0` and `(w.drop 3).take (n - 2 * 3)` has length `1 < 2`, failing `IsPalindromicPeriodicityOfPeriod _ 2`) and `(k = 1, l = 3)` in `(b)` (where `2k + l - n < 0`). Amended versions are proved in `isPalindromicPeriodicityOfPeriod_nested_left` (`c₂ < c₁`) and `isPalindromicPeriodicityOfPeriod_nested_right` (`c₁ < c₂`, both on the symmetric nested factor `w[n+1-k-l..k+l]` and on `w[k+1..k+l]`).

---

### 5. Section 3, Lemma 3.2: Half-Integer Boundary and Positive Shift Offset

- **Source statement**: A $g$-word $w[i+1\dots i+n]$ contains exactly two essential centers of the palindromic periodicity, $i + r$ and $i + r + h$, under the half-integer convention (Section 1) that $w[a - 1/2]$ belongs to $w[a\dots b]$ while $w[b + 1/2]$ does not.
- **Note**:
  1. The proof checks $r + h \le n + 1/2$ when $r \le c$ (and $r + h > 2h$ when $r > c$, actually impossible for a non-empty $g$-word when normalized). Whenever $r_{\mathrm{loc}} + h = n + 1/2$ — in particular in every case where $2(c - r_{\mathrm{loc}}) = h$ — the second essential center falls on the right endpoint $(i + n) + 1/2$, which is excluded by `FactorContainsCenter (i + 1) (i + n)` while belonging to the closed interval $[i + 1/2, (i + n) + 1/2]$.
  2. For positive embedding offset $i > 0$, the local offset inside $w[i+1\dots i+n]$ is the shifted normalized offset `twoR_loc = normalizeOffset (twoR - 2 * i) twoH`, so the two essential centers in the closed interval are $i + r_{\mathrm{loc}}$ and $i + r_{\mathrm{loc}} + h$, rather than $i + r$.
- **Lean witnesses & repair (`GWords.lean`)**: `lemma_3_2_boundary_counterexample` (`w = [0, 1, 0, 0, 1, 0]`, `twoR = 1, twoH = 6, i = 0, n = 3`, where `r + h = 7/2 = n + 1/2`) and `lemma_3_2_shift_counterexample` (`w = List.replicate 16 0`, `twoR = 3, twoH = 8, i = 1, n = 6`, where `2 * i + twoR` and `2 * i + twoR + twoH` are not essential centers of `w`). `isGWord_essential_centers_in_closed_interval` characterizes the exact closed interval, and `isGWord_essential_centers_halfInt_convention` proves `FactorContainsCenter` holds for the second center iff `twoR_loc + twoH ≤ 2 * n`.

---

### 6. Section 3, Theorem 3.3(b): Proof Reference to Lemma 1.4

- **Source proof**: "The embedding palindromic periodicity has period $2h$, the $g$-word has period $g$ which divides $2h$ so part (b) follows from Lemma 1.4."
- **Note**: Lemma 1.4 (`hasPeriod_of_infix_dvd`) requires $|u| \ge 2h$, whereas a $g$-word has length $|u| = 2h - g < 2h$.
- **Lean repair (`GWords.lean`)**: `isGWord_hasPeriod_ambient` and `isGWord_isPalindromicPeriodicityAt_ambient` prove the theorem's conclusion directly by reflecting positions outside $u$ inside each $2h$-period across an essential center back into $u$.

---

### 7. Section 3, Theorem 3.4 Proof: Proof Gap in the Embedded-$g$-Word Reduction

- **Source proof**: Sets $i = \lfloor(c_1 - r_1)/h_1\rfloor$ (a typographical slip for $\lfloor(c - r_1)/h_1\rfloor$), notes that $r_1 + i h_1$ is the largest essential center of the first palindromic periodicity less than or equal to $c$, claims $w[1\dots 2(r_1 + i h_1) - 1]$ contains a $g'$-word for $(r_2, h_2)$ to which Theorem 3.3 applies, and writes $\gcd(2(r_2 - (r_1 + i)h_1), 2h_2)$.
- **Note**:
  1. $2(r_2 - (r_1 + i)h_1)$ is a typographical slip for $2(r_2 - (r_1 + i h_1))$.
  2. The prefix $w[1\dots 2(r_1 + i h_1) - 1]$ need not contain a nonempty $g'$-word: when $g' = \gcd(2(r_2 - (r_1 + i h_1)), 2h_2) = 2h_2$, we have $2h_2 - g' = 0$, so no nonempty $g'$-word is obtained.
- **Lean witness & proof (`DoublePeriodicity.lean`)**: `theorem_3_7_proof_gap_witness` exhibits a length-`17` word `w` satisfying `IsDoublePalindromicPeriodicity w 1 8 5 12` (`g = 4`, threshold `16 ≤ 17`) for which `i = 2` gives prefix length `L = 16 < 17`, `g' = 12 = twoH₂`, and `twoH₂ - g' = 0` (so no nonempty `g'`-word is obtained from `2h₂ - g'`). Theorem 3.4 itself is proved directly — and in fact already from the sharper Fine–Wilf threshold $2h_1 + 2h_2 - \gcd(2h_1, 2h_2) \le |w|$ — via a cyclic reflection-shift argument in `hasPeriod_gcd_of_isDoublePalindromicPeriodicity_sharp`, `hasPeriod_gcd_of_isDoublePalindromicPeriodicity`, and `isPalindromicPeriodicityOfPeriod_gcd_of_isDoublePalindromicPeriodicity`.

---

### 8. Section 3, Fine–Wilf Specialization: Reversed Divisibility Condition

- **Source statement**: "Note that if $2(r_2 - r_1)$ divides $h_1$ and $h_2$ then the theorem turns into the Fine and Wilf Lemma."
- **Note**: The divisibility is reversed. Having $2(r_2 - r_1)$ divide $h_1$ and $h_2$ forces $\gcd(2(r_2 - r_1), 2h_1, 2h_2) = 2|r_2 - r_1|$ (and excludes $r_1 = r_2$), which can be strictly smaller than $\gcd(2h_1, 2h_2)$. The condition making $\gcd(2(r_2 - r_1), 2h_1, 2h_2) = \gcd(2h_1, 2h_2)$ is $\gcd(2h_1, 2h_2) \mid 2(r_2 - r_1)$.
- **Lean witness & repair (`DoublePeriodicity.lean`)**: `fine_wilf_specialization_reversed_dvd_counterexample` checks the length-`18` word `[0, 1]^9` with `(twoR₁, twoH₁, twoR₂, twoH₂) = (2, 8, 4, 12)`, where `2 ∣ 4` and `2 ∣ 6` yet `gcd(2, 8, 12) = 2 ≠ 4 = gcd(8, 12)`. The repaired specialization is proved in `doublePalindromicPeriodicity_fineWilf_specialization`.

---

### 9. Section 3, Tables 1 and 2: Sub-Period Lengths

- **Source tables**: Table 1 lists lengths $16$ down to $6$, and Table 2 lists lengths $18$ down to $8$, both for $h_1 = 4$, $h_2 = 6$ ($2h_1 = 8$, $2h_2 = 12$).
- **Note**: By definition, a palindromic periodicity of half-period $h_2 = 6$ has length $|w| \ge 2h_2 = 12$ (`twoH₂ ≤ w.length`). Entries in columns $11$ down to $6$ (and $6$–$7 < 2h_1 = 8$) represent truncated factors rather than full double palindromic periodicities under the paper's definition.
- **Lean verification (`DoublePeriodicity.lean`)**: `table_short_lengths_not_full_doublePalindromicPeriodicity` proves `w.length < 12 → ¬ IsDoublePalindromicPeriodicityAt w twoR₁ 8 twoR₂ 12`. Every cell of length $\ge 12$ across both tables is verified in full: `table_1_hasPeriod` and `table_1_all_witnesses` establish both universal `List.HasBoundedPeriod` bounds and exact `List.minimalPeriod` tightness witnesses across all $60$ length-$12\dots 16$ cells of Table 1 (`table1ExpectedPeriod`), and `table_2_hasPeriod_two` (with `table_2_hasPeriod_two_of_thirteen_le` for the Table 2 caption) and `table_2_all_witnesses` establish universal period $2$ for all lengths $\ge 12$ and exact `List.minimalPeriod = 2` witnesses across all $84$ length-$12\dots 18$ cells of Table 2.

## Source & Attribution

- **Title**: *Palindromic Periodicities*
- **Author(s)**: Jamie Simpson
- **Copyright**: Copyright © 2024 Jamie Simpson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.05381v2 (`arXiv:2402.05381v2`, submitted 2024-02-07, updated 2024-04-30); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All definitions and theorems live inside `namespace Papers.arxiv_2402_05381` and build directly on the canonical word-periodicity, palindrome, and infinite periodic word definitions (`List.HasBoundedPeriod`, `List.minimalPeriod`, `List.infPrefix`, `List.infSlice`, `List.periodicWord`) from `PaperLib/Combinatorics/Words/Period.lean`, `PaperLib/Combinatorics/Words/Bifix.lean`, and `PaperLib/Combinatorics/Words/Christoffel.lean`:

- [Preliminaries.lean](Papers/arxiv_2402_05381/Preliminaries.lean) — Section 1: finite-word periodicity lemmas (Remark 1.1, Lemmas 1.2–1.6), half-integer (`ℤ/2`) center containment (`FactorContainsCenter`) and palindrome reflection identities (Equations (1.1)–(1.2)), palindromic periodicity predicates (`IsPalindromicPeriodicityWith`, `IsPalindromicPeriodicityAt`, `IsPalindromicPeriodicityOfPeriod`, `IsPalindromicPeriodicity`) and prefix/offset equivalences (Remark 1.7), single-palindrome cyclic replacement, essential vs. non-essential centers (`IsCenterOfPalPrefixOrSuffix`, Remark 1.8), alternative center-sum and distinct-center characterizations, extension from two essential centers, and sharp alphabet-size bounds by center parity (Remark 1.9).
- [Creation.lean](Papers/arxiv_2402_05381/Creation.lean) — Section 2: periodic palindromes as palindromic periodicities (Theorem 2.1), prefixes of suffix-shifted periodic words `u' u^ω` and their reversals `v' v^ω` (`IsPrefixOfSuffixPeriodic`, Theorem 2.2), intersecting palindromes containing each other's centers (Theorem 2.3), consecutive integer vs. half-integer center periods (Remark 2.4), repaired nested-palindrome corollaries (Corollary 2.5), and intersecting palindromes when at least one center lies outside the other palindrome (Theorem 2.6).
- [GWords.lean](Papers/arxiv_2402_05381/GWords.lean) — Section 3, part 1: double palindromic periodicity predicates (`IsDoublePalindromicPeriodicity`, `IsDoublePalindromicPeriodicityAt`), embedded `g`-words (`IsGWord`), divisibility of `g`-word length by `g` (Remark 3.1), essential center localization inside a `g`-word (Lemma 3.2), structural descent helpers, and periodicity of a `g`-word and its ambient palindromic periodicity (Theorem 3.3).
- [DoublePeriodicity.lean](Papers/arxiv_2402_05381/DoublePeriodicity.lean) — Section 3, part 2: concrete length-`60` embedded `g`-word vs. non-`g`-word sharpness example, double palindromic periodicity lemma via cyclic reflection-shift (`hasPeriod_gcd_of_isDoublePalindromicPeriodicity_sharp`, `hasPeriod_gcd_of_isDoublePalindromicPeriodicity`, `isPalindromicPeriodicityOfPeriod_gcd_of_isDoublePalindromicPeriodicity`, Theorem 3.4), repaired Fine–Wilf specialization, and complete universal `HasBoundedPeriod` bounds and `List.minimalPeriod` tightness witnesses across all length-`≥ 12` cells of Tables 1 and 2.
- [../arxiv_2402_05381.lean](Papers/arxiv_2402_05381/) — root export re-importing all four modules.

## Formalized Results

| Source Item | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Remark 1.1 | `border_hasPeriod` | `Preliminaries` |
| Lemma 1.2 (Fine–Wilf) | `fineWilf_hasPeriod` | `Preliminaries` |
| Lemma 1.3 | `hasPeriod_take_drop_sub` | `Preliminaries` |
| Lemma 1.4 | `hasPeriod_of_infix_dvd` | `Preliminaries` |
| Lemma 1.5 | `hasPeriod_append_append_of_overlap` | `Preliminaries` |
| Lemma 1.6 | `hasPeriod_gcd_of_eq_slice` | `Preliminaries` |
| Equations (1.1)–(1.2) & half-integer convention | `FactorContainsCenter`, `getElem_eq_twoC_of_palindrome_slice`, `reverse_slice_eq_of_palindrome_slice`, `not_slice_eq_without_reverse_e1_5` | `Preliminaries` |
| Palindromic periodicity & rotation (Section 1) | `IsPalindromicPeriodicityOfPeriod`, `exists_palindrome_rotate_of_not_odd_odd`, `not_palindrome_rotate_zero_one` | `Preliminaries` |
| Remark 1.7 | `isPalindromicPeriodicityOfPeriod_iff_prefix`, `isPalindromicPeriodicityOfPeriod_iff_exists_isPalindromicPeriodicityWith` | `Preliminaries` |
| Remark 1.8 (essential centers) | `IsCenterOfPalPrefixOrSuffix`, `isCenterOfPalPrefixOrSuffix_essential`, `non_essential_center_not_prefix_or_suffix_witness` | `Preliminaries` |
| Alternative definition (Section 1) | `alt_def_without_length_bound_counterexample`, `isPalindromicPeriodicityWith_iff_forall_center`, `isPalindromicPeriodicityWith_iff_alt`, `isPalindromicPeriodicityWith_iff_alt_distinct` | `Preliminaries` |
| Remark 1.9 | `eq_of_isPalindromicPeriodicityWith_eq_slice`, `card_toFinset_le_of_isPalindromicPeriodicityWith_*` & tight witnesses | `Preliminaries` |
| Theorem 2.1 | `isPalindromicPeriodicityWith_of_palindrome_hasPeriod`, `isPalindromicPeriodicityOfPeriod_of_palindrome_hasPeriod`, `palindrome_hasPeriod_*_factor` | `Creation` |
| Theorem 2.2 | `IsPrefixOfSuffixPeriodic`, `theorem_2_2_short_counterexample`, `isPalindromicPeriodicityWith_of_prefix_periodic_reverse`, `isPalindromicPeriodicityOfPeriod_of_prefix_periodic_reverse` | `Creation` |
| Theorem 2.3 | `isPalindromicPeriodicityWith_union_ordered`, `isPalindromicPeriodicityOfPeriod_union_containing_centers` | `Creation` |
| Remark 2.4 | `hasPeriod_one_of_consecutive_half_centers`, `hasPeriod_two_not_one_consecutive_int_centers_witness` | `Creation` |
| Corollary 2.5 | `corollary_2_5_counterexamples`, `isPalindromicPeriodicityOfPeriod_nested_left`, `isPalindromicPeriodicityOfPeriod_nested_right` | `Creation` |
| Theorem 2.6 | `isPalindromicPeriodicityOfPeriod_union_not_both_centers`, `isPalindromicPeriodicityOfPeriod_union_intersecting` | `Creation` |
| Double PP & `g`-word definitions, Section 3 example, Remark 3.1 | `IsDoublePalindromicPeriodicity`, `IsDoublePalindromicPeriodicityAt`, `IsGWord`, `isGWord_example_line_270`, `IsGWord.dvd_length` | `GWords` |
| Lemma 3.2 | `isGWord_twoR_loc_bounds`, `isGWord_essential_centers_in_closed_interval`, `isGWord_essential_centers_halfInt_convention`, `lemma_3_2_boundary_counterexample`, `lemma_3_2_shift_counterexample` | `GWords` |
| Theorem 3.3 | `isGWord_eq_pow_palindrome`, `isGWord_hasPeriod_ambient`, `isGWord_isPalindromicPeriodicityAt_ambient` (with descent helpers `isGWord_case_eq`, `isGWord_descent_prefix`, `isGWord_square_of_prefix_length_g`, `palindrome_pow_of_prefix_pow`) | `GWords` |
| Sharpness example (after Theorem 3.3) | `example_lines_379_390` | `DoublePeriodicity` |
| Theorem 3.4 (Double Palindromic Periodicity Lemma, Equation (3.1)) | `hasPeriod_gcd_of_isDoublePalindromicPeriodicity_sharp`, `hasPeriod_gcd_of_isDoublePalindromicPeriodicity`, `isPalindromicPeriodicityOfPeriod_gcd_of_isDoublePalindromicPeriodicity`, `theorem_3_7_proof_gap_witness` | `DoublePeriodicity` |
| Fine–Wilf specialization (after Theorem 3.4) | `fine_wilf_specialization_reversed_dvd_counterexample`, `doublePalindromicPeriodicity_fineWilf_specialization` | `DoublePeriodicity` |
| Tables 1 and 2 (Figures 1 and 2) | `table1ExpectedPeriod`, `table_1_hasPeriod`, `table_1_all_witnesses`, `table_1_witnesses`, `table_1_nonsharp_zero_zero_twelve`, `table_2_hasPeriod_two`, `table_2_hasPeriod_two_of_thirteen_le`, `table_2_all_witnesses`, `table_2_witnesses`, `table_2_nonsharp_zero_one_twelve`, `table_short_lengths_not_full_doublePalindromicPeriodicity` | `DoublePeriodicity` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2402_05381
lake exe axioms --module Papers.arxiv_2402_05381
```
