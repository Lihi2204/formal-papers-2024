# Lean 4 Formalization of *On min-base palindromic representations of powers of 2* (`arXiv:2401.07351`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Donald L. Kreher and Douglas R. Stinson's preprint *On min-base palindromic representations of powers of 2*, using Mathlib's `Nat.digits`, `List.Palindrome`, and `Nat.choose` together with reusable palindromic-representation and Nagell–Ljunggren infrastructure.

## Formalization Notes

The notes below record compiled mathematical statement and proof-step discrepancies found while formalizing Donald L. Kreher and Douglas R. Stinson, *On min-base palindromic representations of powers of 2* (`arXiv:2401.07351`, dated 2024-01-14; staged in `main.tex`). Every item below concerns compiled text before `\end{document}` and is paired with a compiling Lean counterexample and a repaired formal statement.

---

### 1. Missing Base Constraint `b = 2^x - 1` in Corollary 1.3

- **Source location**: `main.tex`, Section 1, Corollary 1.3 following Lemma 1.2, lines 254–265 (`arXiv:2401.07351`, 2024-01-14).
- **Note**: Corollary 1.3 states: *"If `n = xk + r` with `r ≥ 0` and `2^r * binom(k, ⌈k/2⌉) < b`, then `2^n` has a representation in base `b` in binomial form."* While the proof immediately sets `b = 2^x - 1`, that relation is omitted from the statement itself, leaving `b` unconstrained relative to `x`.
- **Counterexample (`Papers.arxiv_2401_07351.corollary_binom_counterexample`)**: Take `n = 2`, `x = 2`, `k = 1`, `r = 0`, and `b = 4`. Then `1 < b`, `n = x * k + r`, `r ≥ 0`, and `2^0 * binom(1, 1) = 1 < 4 = b`, yet `2^2 = 4 = (1, 0)_4` is not palindromic and does not have binomial form in base `4` (indeed `4 ≠ 2^y - 1` for every `y`).
- **Amended statement (`Papers.arxiv_2401_07351.corollary_binom_two_pow`)**: Adding the hypothesis `b = 2 ^ x - 1` (which, together with `2 ^ r * k.choose ((k + 1) / 2) < b`, forces `1 < b` and `2 ≤ x`) restores validity for all parameters.

---

### 2. One-Digit Case (`k = 0`) in Lemma 2.1

- **Source location**: `main.tex`, Section 2, Lemma 2.1, lines 278–291 (`arXiv:2401.07351`, 2024-01-14).
- **Note**: Lemma 2.1 states that if the base-`b` representation of `2^n` is a multiple `α` of a binomial representation, then `b = 2^x - 1` for some integer `x ≤ n` and `α` is a power of `2`. However, a one-digit representation (`k = 0`) of `2^n` in any base `b > 2^n` has the form `2^n = (2^n)_b = 2^n * (binom(0, 0))_b`, which is a multiple `α = 2^n` of a one-digit binomial representation (matching the classification of `2^1 = 2 · (1)_3` with `k = 0` as binomial form in Table 3, line 589). Because `(b + 1)^0 = 1`, `b + 1` need not divide `2^n`.
- **Counterexample (`Papers.arxiv_2401_07351.lemma_bin_counterexample`)**: Take `n = 1`, `b = 4` (`1 < b`, `0 < n`), `k = 0`, and `α = 2`. Then `2^1 = (2)_4 = 2 · (binom(0, 0))_4` is a valid binomial-form representation in base `4`, yet `4 ≠ 2^x - 1` for every integer `x`. (At `n = 0` and `b = 3`, `2^0 = 1 = 1 · (1)_3` also yields `b = 2^2 - 1` with `x = 2 ≰ 0`.)
- **Amended statement (`Papers.arxiv_2401_07351.lemma_bin_of_two_digits_le`)**: Requiring at least two digits (`2 ≤ (Nat.digits b (2 ^ n)).length`, i.e., `1 ≤ k`) ensures `(b + 1) ∣ (b + 1)^k ∣ 2^n`, yielding `2 ≤ x ≤ n`, `b = 2^x - 1`, and multiplier `2^r`.

---

### 3. Base-`z` Representation of `z^n - 1` and Domain Bounds in Theorem 3.2

- **Source location**: `main.tex`, Section 3, Theorem 3.2, lines 687–694, and the remark on line 697 (`arXiv:2401.07351`, 2024-01-14).
- **Discrepancies**:
  1. Part (III) states that `z^n - 1` has the `n`-digit palindromic representation `(1, 1, ..., 1)_z`. For `z ≥ 3`, the repunit `(1, 1, ..., 1)_z` evaluates to `(z^n - 1)/(z - 1)`, not `z^n - 1`; the actual base-`z` expansion of `z^n - 1` (`z ≥ 2`, `n ≥ 1`) consists of `n` digits equal to `z - 1`. (Additionally, the left-hand sides of parts (I)–(III) print `z = (...)_z` rather than `z^n`, `z^n + 1`, and `z^n - 1`.)
  2. Radix bases must satisfy `z ≥ 2` (`z = 1` is invalid), and parts (II), (III), and `b(2^n ± 1) = 2` require `n ≥ 1` (at `n = 0`, `2^0 - 1 = 0` is non-positive and `2^0 + 1 = 2` has `b(2) = 3 ≠ 2`).
- **Counterexamples**:
  - `Papers.arxiv_2401_07351.theorem_easy_III_counterexample`: at `z = 3, n = 2`, `(1, 1)_3 = 4 ≠ 8 = 3^2 - 1`, whereas `Nat.digits 3 (3^2 - 1) = [2, 2]`.
  - `Papers.arxiv_2401_07351.corollary_easy_zero_counterexample`: at `n = 0`, `PaperLib.Nat.minPalindromicBase (2^0 + 1) = 3 ≠ 2`.
- **Amended statements**: `Papers.arxiv_2401_07351.theorem_easy_I` (`2 ≤ z`), `Papers.arxiv_2401_07351.theorem_easy_II` (`2 ≤ z, 1 ≤ n`), `Papers.arxiv_2401_07351.theorem_easy_III` (`2 ≤ z, 1 ≤ n`, digits `z - 1`), and `Papers.arxiv_2401_07351.corollary_easy_two_pow_pm_one` (`1 ≤ n`).

---

### 4. Square `N = 9` Step in the Proof of Theorem 1.1 (`Theorem [K. Brown]`)

- **Source location**: `main.tex`, Section 1, proof of Theorem 1.1, lines 194–196 (`arXiv:2401.07351`, 2024-01-14).
- **Note**: The proof writes that every square `N = a^2 > 4` has the base-`(a - 1)` palindromic representation `(1, 2, 1)_{a - 1}`. At `a = 3` (`N = 9`), the base is `a - 1 = 2`, so the digit `2` is not strictly less than the base `2`.
- **Counterexample (`Papers.arxiv_2401_07351.proof_step_nine_erratum_witness`)**: `¬ (Nat.ofDigits 2 [1, 2, 1] = 9 ∧ ∀ d ∈ [1, 2, 1], d < 2)`.
- **Resolution**: Theorem 1.1 itself (`Papers.arxiv_2401_07351.kBrown_theorem`) holds unconditionally because `9 = (1, 0, 0, 1)_2` gives `b(9) = 2 ≠ 8`, and `(1, 2, 1)_{a - 1}` is valid for all `a ≥ 4`.

---

### 5. Zero-Exponent Boundary (`n = 0`) in Lemma 2.8(1)

- **Source location**: `main.tex`, Section 2, Lemma 2.8, lines 464–470 and proof lines 486–487 (`arXiv:2401.07351`, 2024-01-14).
- **Note**: Part (1) states `n > k(x - 1)` for a `(k + 1)`-digit base-`(2^x - 1)` palindromic representation of `2^n`, using `2^n ≥ b^k + 1` in the proof. When `n = 0` and `k = 0`, the single digit `c_0 = c_k = 1` satisfies `2^0 = 1 = (1)_3` in base `b = 2^2 - 1 = 3`, so `n > k(x - 1)` becomes `0 > 0`, which is false.
- **Boundary witness (`Papers.arxiv_2401_07351.lemma_L2_3_part1_zero_note`)**: At `n = 0`, `x = 2`, `b = 3`, `2^0 = 1` is a 1-digit base-`3` palindrome (`k = 0`), while `¬ (0 * (2 - 1) < 0)`.
- **Amended statement (`Papers.arxiv_2401_07351.lemma_L2_3_part1`)**: Adding the positive-exponent guard `0 < n` makes `k * (x - 1) < n` hold for all `k ≥ 0`.

---

### 6. Minor Editorial and Domain Notes

- **Section 1 (line 117)**: In the unnumbered remark reducing leading and trailing zeros (`z` zero digits on each end), the identity is printed as `N = b^{z-1} M`, whereas shifting by `z` positions gives `N = b^z M`.
- **Section 1 (line 141)**: The remark `N = (1, 1)_{N - 1}` produces a valid radix `N - 1 > 1` for `N ≥ 3`; for `N = 1, 2`, palindromic representations exist directly as `1 = (1)_2` and `2 = (2)_3` (`Papers.arxiv_2401_07351.remark_exists_palindromic`).
- **Section 1 (line 145)**: The prose states that Table 1 enumerates `b(N)` for all `N ≤ 100`, whereas Table 1 (`lines 149–177`) lists `1 ≤ N ≤ 99` (`Papers.arxiv_2401_07351.table1_exact`) and omits `N = 100` (where `PaperLib.Nat.minPalindromicBase 100 = 3` via `100 = (1, 0, 2, 0, 1)_3`, proved in `Papers.arxiv_2401_07351.minPalindromicBase_hundred`).
- **Section 2 (line 418)**: Inside Example 2.7 (`lines 417–420`), the factorization is printed as `$2^{15-1} = 7 \times 31 \times 151$`, whereas `2^{15-1} = 16384 ≠ 32767` (`Papers.arxiv_2401_07351.example_fifteen_erratum_witness`); the intended identity is `$2^{15} - 1 = 7 \times 31 \times 151 = 217 \times 151$` (`Papers.arxiv_2401_07351.example_fifteen_base_151`).
- **Section 3 (line 708)**: In the repunit display `y^q = (1, 1, 1, ..., 1)_z`, the subscript `z` is a typographical substitution for `x` from equation `(4)`.
- **Section 4 (lines 740–745)**: Conjectures `(a)` and `(b)` (`Papers.arxiv_2401_07351.ConjectureA`, `ConjectureB`) apply to `n ≥ 1` (`b(2^0) = b(1) = 2 ≠ 2^x - 1`), and Conjecture `(c)` (`Papers.arxiv_2401_07351.ConjectureC`) applies to `a ≥ 2` (`Papers.arxiv_2401_07351.conjectureC_boundary_sharpness` checks `a = 0` and `a = 1`).
- **Appendix Table 4 (line 813)**: The caption reads `n ≤ 25` while the body of the table (`lines 818–847`) lists all `30` entries `1 ≤ n ≤ 30` (`Papers.arxiv_2401_07351.table5_verified`). (In `main.tex`, the two Appendix tables carry internal `.tex` label identifiers `tab5` and `tab4` in reverse order, compiling as Table 4 and Table 5 respectively.)

## Source & Attribution

- **Title**: *On min-base palindromic representations of powers of 2*
- **Authors**: Donald L. Kreher, Douglas R. Stinson
- **Source**: https://arxiv.org/abs/2401.07351 (`arXiv:2401.07351v1`, dated 2024-01-14; staged from `main.tex`)
- **Copyright**: Copyright © 2024 Donald L. Kreher and Douglas R. Stinson.
- **Source Paper License**: CC BY 4.0 (Creative Commons Attribution 4.0 International — https://creativecommons.org/licenses/by/4.0/, legal code at https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided without warranties of any kind under the terms of the CC BY 4.0 license (Section 5).
- **Modifications & Non-Endorsement**: These Lean 4 modules, and `README.md` constitute an AI-generated adaptation and formalization of the source preprint. No endorsement of this formalization by the original authors is implied.

## Scope

- **Standard axioms (`propext`, `Classical.choice`, `Quot.sound`)**: All results — Sections 1, 2, 3 (including Theorems 3.1, 3.2, and 3.3 (`Papers.arxiv_2401_07351.theorem_bugeaud_mihailescu`, proved via `PaperLib.Nat.bugeaudMihailescu_nagellLjunggren` in `PaperLib.NumberTheory.Diophantine.PalindromicDigits.NagellLjunggren`)), Section 4, and all verified computational tables (`Table 1` for `1 ≤ N ≤ 99`, `Table 2` for `n ≤ 20`, `Table 3` for `1 ≤ n ≤ 64`, `Table 4` for `1 ≤ n ≤ 30`, and `Table 5` for `p ^ n < 2 ^ 30` with `3 ≤ p ≤ 29`) — are proved unconditionally under standard Lean axioms.
- **Open conjectures & search boundary**: Conjectures `(a)`–`(e)` of Section 4 (`Papers.arxiv_2401_07351.ConjectureA`–`E`) are formalized as `Prop` definitions accompanied by conditional implications (`ConjectureB → ConjectureA`, `ConjectureB → ConjectureE`) and partial unconditional bounds. The paper's large-scale computer search remark for *all* bases up to `2 ^ n` for `n < 64` (`main.tex`, lines 667–670) is not exhaustively verified in Lean beyond `PaperLib.Nat.minPalindromicBase (2 ^ n) = 2 ^ x - 1` for `1 ≤ n ≤ 64` and all 3-digit non-binomial representations for `n ≤ 20`.

## Module Mapping

| Source section | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Section 1 (Introduction, lines 71–275) | `Papers/arxiv_2401_07351/Basic.lean` | Fast palindrome verifier (`isPalBoolFast`, `noPalLoop`), `2023` examples (including equation `(1)`), full Table 1 (`table1_exact` for `1 ≤ N ≤ 99`) and `minPalindromicBase_hundred`, Theorem 1.1 (`kBrown_theorem`), Lemma 1.2 (`lemma_binom`), amended Corollary 1.3 (`corollary_binom_two_pow`) and counterexample (`corollary_binom_counterexample`) |
| Section 2, part 1 (lines 276–458) | `Papers/arxiv_2401_07351/ThreeDigits.lean` | Amended Lemma 2.1 (`lemma_bin_of_two_digits_le`) and counterexample (`lemma_bin_counterexample`), Lemma 2.2 (`lemma_marco`), Corollary 2.3 (`corollary_leonard_two`), Theorems 2.4–2.6 (`theorem_three_digit_palindrome`, `theorem_three_digit_binomial_form`, `theorem_one_c_one_non_binomial`), Example 2.7 (`example_fifteen_base_151`, `example_fifteen_erratum_witness`), Table 2 validity and exhaustiveness (`tableK2_entries_valid`, `tableK2_exhaustive`) |
| Section 2, part 2 (lines 460–671) | `Papers/arxiv_2401_07351/PowersOfTwo.lean` | Lemma 2.8 (`lemma_L2_3_part1`, `lemma_L2_3_part2`, `lemma_L2_3_part1_zero_note`), Theorem 2.9 square-root bound (`theorem_sqrt_binomial_form`), Table 3 binomial-form and `L2.3` status (`tablePowersOfTwo_binomial_and_upper`, `tablePowersOfTwo_L2_3_status`), and exact minimum-base verification for `1 ≤ n ≤ 64` (`tablePowersOfTwo_exact`) |
| Sections 3–4 & Appendix (lines 673–970) | `Papers/arxiv_2401_07351/Extensions.lean` | Theorem 3.1 (`theorem_leonard_p`), amended Theorem 3.2 (`theorem_easy_I`–`III`, `corollary_easy_two_pow_pm_one`) and counterexamples, Nagell–Ljunggren equation `(4)` equivalence and Theorem 3.3 (`theorem_bugeaud_mihailescu`), Appendix Table 4 (`table5_verified`, `table5_exhaustive`) and Table 5 (`table4_verified`, `table4_exhaustive`), Conjectures `(a)`–`(e)` and conditional implications (`conjectureB_implies_conjectureA`, `conjectureB_implies_conjectureE`, `minPalindromicBase_two_pow_sq_le`) |
| Reusable foundations | `PaperLib/NumberTheory/Diophantine/PalindromicDigits/{Basic,BinomialForm,NagellLjunggren}.lean` | Domain-agnostic palindromic representations, `PaperLib.Nat.minPalindromicBase`, binomial-form criteria, elementary central-binomial bounds, and the unconditional Nagell–Ljunggren classification & corollaries |

## Build & Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --root Papers
```
