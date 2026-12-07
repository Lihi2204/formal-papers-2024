# Remark on Pascal's Triangle (`arXiv:2405.13060v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The items below record minor boundary-hypothesis clarifications needed when translating statements from `remarkonpascalstriangle.tex` (`arXiv:2405.13060v2`) into Lean 4.

### 1. Boundary Coordinates `i = 0` or `j = 0` in Theorem 1 (`remarkonpascalstriangle.tex:102-106`)

- **Source statement**: Theorem 1 (`remarkonpascalstriangle.tex:102-103`) states that for all $n, i, j \in \mathbb{N}$ with $n = i + j > 1$, $\binom{n}{i} = \binom{n-1}{i} + \binom{n-1}{i-1}$, and line 106 rewrites this in factorial form as
  $$\frac{n!}{i!\,j!} = \frac{(n-1)!}{i!\,(j-1)!} + \frac{(n-1)!}{(i-1)!\,j!}.$$
- **Note**: When $i = 0$ or $j = 0$ (for example, $(n, i, j) = (2, 0, 2)$ satisfies $n = i + j = 2 > 1$), $i - 1$ or $j - 1$ falls outside $\mathbb{N} = \{0, 1, 2, \dots\}$. With the standard convention $\binom{m}{k} = 0$ for $k < 0$ or $k > m$ (implicit at line 122), the recurrence holds on the boundary, whereas neither the factorial ratio expression nor truncated subtraction in $\mathbb{N}$ (`0 - 1 = 0`) satisfies the identity at $(2, 0, 2)$:
  $$\frac{1!}{0!\,1!} + \frac{1!}{0!\,2!} = 1 + \frac{1}{2} = \frac{3}{2} \neq 1 = \frac{2!}{0!\,2!}.$$
- **Formalization & counterexample**: In `Papers/arxiv-2405.13060/PascalTriangle.lean`, `factorialEntry_add_of_pos` and `choose_eq_choose_add_of_pos` state Theorem 1 under the interior hypotheses `0 < i` and `0 < j` (which also ensure `1 < n`), and `factorialEntry_boundary_counterexample` mechanically verifies the failure at `(n, i, j) = (2, 0, 2)`.

### 2. Base Hypothesis `1 < b` in the Digit Floor Lemma (`remarkonpascalstriangle.tex:185`)

- **Source statement**: At `remarkonpascalstriangle.tex:185`, "A lemma" states that in base $b \in \mathbb{N}$, the $k$-th digit $n_k$ of $n$ is $n_k = \lfloor n/b^k \rfloor - b \cdot \lfloor n/b^{k+1} \rfloor$.
- **Clarification**: The preceding paragraph (`remarkonpascalstriangle.tex:168`) introduces base-$b$ expansions "for any integer $b > 1$". In `Papers/arxiv-2405.13060/BaseDigitsLegendre.lean`, `baseDigit_eq_div_sub` and `baseDigit_eq_floor_sub` carry the explicit hypothesis `1 < b`.

## Source & Attribution

- **Title**: *Remark on Pascal's Triangle*
- **Author(s)**: Chaim Goodman-Strauss
- **Copyright**: Copyright © 2024 Chaim Goodman-Strauss (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.13060 (`arXiv:2405.13060v2`); arXiv math.HO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization covers all definitions, lemmas, and theorems in the compiled source `remarkonpascalstriangle.tex` (`arXiv:2405.13060v2`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Pascal's Triangle & Factorial Coordinates** (`Papers/arxiv-2405.13060/PascalTriangle.lean`):
   - Defines the rational factorial coordinate entry `factorialEntry n i j = (n! : ℚ) / (i! * j!)` for `n = i + j`.
   - Proves Pascal's addition recurrence (**Theorem 1**, `factorialEntry_add_of_pos` and `choose_eq_choose_add_of_pos`) on interior coordinates `0 < i`, `0 < j` (see `## Formalization Notes` for the boundary convention when `i = 0` or `j = 0`).
   - Proves by induction on `n` via Theorem 1 that `(i! * j!) ∣ n!` and `factorialEntry n i j = (Nat.choose n i : ℚ)` is an integer (**Theorem 2**, `factorialEntry_eq_choose`, `exists_int_eq_factorialEntry`).

2. **Place-Value Digits, Legendre's Formula & Theorem 3** (`Papers/arxiv-2405.13060/BaseDigitsLegendre.lean`):
   - Defines the `k`-th base-`b` digit `baseDigit b n k = (Nat.digits b n).getD k 0` and proves the floor formula `n_k = ⌊n / b^k⌋ - b * ⌊n / b^(k + 1)⌋` (**"A lemma"**, `baseDigit_eq_div_sub` and `baseDigit_eq_floor_sub`) for bases `1 < b`.
   - Proves Legendre's 1808 prime-power series for `padicValNat p n!` both as a bounded finite sum (`padicValNat_factorial_eq_sum`) and as an eventually-vanishing infinite sum (`padicValNat_factorial_eq_tsum`, **"Another lemma"**).
   - Telescopes the digit floor formula inside Legendre's series to prove `(p - 1) * padicValNat p n! = n - N` and `padicValNat p n! = (n - N) / (p - 1)` (**Theorem 3**, `sub_one_mul_padicValNat_factorial_eq`, `padicValNat_factorial_eq_sub_digitSum_div`, and `padicValNat_factorial_eq_sub_digitSum_div_rat`).

3. **Base-`b` Carries, Theorem 4 & Kummer's Theorem (1852)** (`Papers/arxiv-2405.13060/CarriesKummer.lean`):
   - Models column-wise base-`b` addition carries `carryAt b i j k` and total carry count `carryCount b i j`.
   - Proves the carry-digit-sum balance `N + b * c = I + J + c`, non-negativity `N ≤ I + J` (`digitSum_le_add_digitSum`), and `c = (I + J - N) / (b - 1)` (**Theorem 4**, `sub_one_mul_carryCount_eq`, `carryCount_eq_sub_digitSum_div`).
   - Combines Theorem 3 and Theorem 4 to deduce **Kummer's Theorem (1852)**: for prime `p` and `n = i + j`, `padicValNat p (Nat.choose n i) = carryCount p i j` (`padicValNat_choose_eq_carryCount` and `padicValNat_factorial_div_eq_carryCount`).

4. **Binary Stopping Carries & Sierpiński Structure** (`Papers/arxiv-2405.13060/BinarySierpinski.lean`):
   - Defines binary stopping carries (`IsStoppingCarry i j k`: `carryAt 2 i j k = 1` and `carryAt 2 i j (k + 1) = 0`) and special place positions (`IsSpecialPlace n i j k`: `n_k = 1`, `i_k = 0`, `j_k = 0` in binary).
   - Proves the **Stopping Carry Lemma** (`stoppingCarry_spec` and `exists_stoppingCarry_of_exists_carry`): every binary sum with a carry has a stopping carry, and at any stopping carry position `k ≥ 1`, `i_k = 0`, `j_k = 0`, and `n_k = 1`.
   - Proves that the `1`'s place (`k = 0`) is never special (`not_isSpecialPlace_zero`) and establishes the Sierpiński fractal characterization (`even_choose_iff_exists_specialPlace`, `even_choose_iff_exists_testBit`): for `n = i + j`, `Nat.choose n i` is even if and only if there exists a special place position `k ≥ 1` where `n` has bit `1` and both `i` and `j` have bit `0`.

## Module Map

- `Papers/arxiv-2405.13060.lean` — root export module.
- `Papers/arxiv-2405.13060/PascalTriangle.lean` — factorial coordinates, Theorem 1, and Theorem 2.
- `Papers/arxiv-2405.13060/BaseDigitsLegendre.lean` — base-`b` digit floor lemma, Legendre's formula, and Theorem 3.
- `Papers/arxiv-2405.13060/CarriesKummer.lean` — base-`b` carries, Theorem 4, and Kummer's theorem (1852).
- `Papers/arxiv-2405.13060/BinarySierpinski.lean` — binary stopping carries, special positions, and evenness in Pascal's triangle.
- `## Formalization Notes` — formalization notes on boundary hypotheses in `arXiv:2405.13060v2`.
