# Enumeration of $(a, b)$-Parking Functions (`arXiv:2412.11222`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of AJ Bu and Doron Zeilberger's bijective and inductive proof enumerating
$(a, b)$-parking functions of length $n$.

## Formalization Notes

The notes below record three boundary-condition discrepancies identified while formalizing
AJ Bu and Doron Zeilberger, *A Short Proof that the number of $(a,b)$-parking functions of
length $n$ is $a(a+bn)^{n-1}$* (`main.tex`, `arXiv:2412.11222`,
Dec. 20, 2024 source revision). Each item is accompanied by a compiling Lean counterexample on
canonical carriers and the sharp amended theorem in `Papers.arxiv_2412_11222.Enumeration`.

### 1. Unsplit Algebraic Recurrence Identity at $a + bn - 1 = 0$

- **Source location**: `main.tex`, lines 67–73 (Short
  Proof, displayed recurrence for $q(n, a, b) := a(a+bn)^{n-1}$).
- **Note**: The displayed algebraic identity
  $$
    a(a+bn)^{n-1} = \sum_{r=0}^{n} \binom{n}{r} (a+br-1)(a+bn-1)^{n-r-1}
  $$
  writes the $r = n$ summand (which represents the $n = 0$ boundary value $q(0, a+bn-1, b) = 1$)
  as $(a+bn-1)(a+bn-1)^{-1}$. When $a + bn - 1 = 0$ — in particular, for $(1, 0)$-parking
  functions ($a = 1$, $b = 0$) of any positive length $n \ge 1$ — $(1, 0)$-parking functions form
  a nonempty singleton set $\{(1, \dots, 1)\}$ of size $1$, yet the $r = n$ term involves
  $0 \cdot 0^{-1}$, which is indeterminate ($0/0$) in standard arithmetic and evaluates to $0$
  rather than $1$ in field arithmetic.
- **Lean counterexample**: `Papers.arxiv_2412_11222.counterexample_recurrence_sum_a1_b0` in
  `Papers/arxiv_2412_11222/Enumeration.lean` proves at $(n, a, b) = (2, 1, 0)$ over `ℚ`:
  $$
    1 \cdot (1 + 0 \cdot 2)^{2 - 1} = 1 \neq 0 = \sum_{r=0}^{2} \binom{2}{r} (1 + 0 \cdot r - 1)(1 + 0 \cdot 2 - 1)^{2 - r - 1}.
  $$
- **Amended statements**:
  - `Papers.arxiv_2412_11222.abFormula_recurrence_ring` and `abFormula_recurrence_int` separate
    out the $r = n$ boundary term $1$:
    $$
      a(a+bn)^{n-1} = 1 + \sum_{r=0}^{n-1} \binom{n}{r} (a+br-1)(a+bn-1)^{n-r-1},
    $$
    which involves only nonnegative exponents and holds unconditionally for all $n \ge 1$ and all
    $a, b \in \mathbb{Z}$ (including $a = 1, b = 0$).
  - `Papers.arxiv_2412_11222.abFormula_recurrence_rat` and `abFormula_recurrence_real` retain
    the full sum over $0 \le r \le n$ with integer exponents under the explicit hypothesis
    $a + bn - 1 \neq 0$.

### 2. Bijection and Combinatorial Recurrence at $a = 0$

- **Source location**: `main.tex`, lines 50–52 and 58–65.
- **Note**: $(a, b)$-parking functions are defined for all nonnegative integers $a, b \ge 0$,
  and the Short Proof states that for every $0 \le r \le n$, the subset of $\mathcal{P}(n, a, b)$
  having exactly $r$ ones is in bijection with $\mathcal{B}_{n,r} \times \mathcal{P}(n-r, a+br-1, b)$,
  yielding $p(n, a, b) = \sum_{r=0}^n \binom{n}{r} p(n-r, a+br-1, b)$. When $a = 0$ (for instance
  $(n, a, b, r) = (1, 0, 1, 1)$, where $a + br - 1 = 0 \ge 0$), every $(0, 1)$-parking function
  of length $1$ would satisfy $1 \le x'_1 \le 0$, so the left-hand subset is empty (cardinality $0$),
  whereas $\mathcal{B}_{1,1} \times \mathcal{P}(0, 0, 1)$ has cardinality $1$. Moreover, at $r = 0$,
  $a + br - 1 = -1$ falls outside $\mathbb{N}$ (and even if $\mathcal{P}(1, -1, 1)$ is defined by
  the same inequality, $p(1, 0, 1) = 0 \neq 0 + 1 = \binom{1}{0}p(1, -1, 1) + \binom{1}{1}p(0, 0, 1)$).
- **Lean counterexamples**:
  - `Papers.arxiv_2412_11222.counterexample_bijection_a0` proves that `abParkingWithOnes 1 0 1 1`
    is empty while `(Finset.powersetCard 1 Finset.univ ×ˢ abParkingFunctions 0 0 1).card = 1`.
  - `Papers.arxiv_2412_11222.counterexample_p_recurrence_a0` proves
    `abParkingCount 1 0 1 ≠ Nat.choose 1 0 * ... + Nat.choose 1 1 * abParkingCount 0 0 1`.
- **Amended statements**: `Papers.arxiv_2412_11222.oneDeletionEquiv`, `card_abParkingWithOnes`,
  and `abParkingCount_recurrence` assume `1 ≤ a`, while the $a = 0$ boundary case for $n \ge 1$ is
  handled directly by `abParkingCount_zero_mid`.

### 3. Initial Conditions and Enumeration Formula at $(n, a) = (0, 0)$

- **Source location**: `main.tex`, lines 56 and 65 (Fact
  and Short Proof boundary conditions).
- **Note**: At length $n = 0$ and $a = 0$, the empty tuple of length $0$ vacuously satisfies
  the $(0, b)$-parking inequality $x'_i \le 0 + b(i - 1)$ for $1 \le i \le 0$, so $p(0, 0, b) = 1$.
  However, the stated initial condition $p(n, 0, b) = 0$ omits the side condition $n \ge 1$ (giving
  $p(0, 0, b) = 0$ in conflict with $p(0, a, b) = 1$), and the closed form $a(a + bn)^{n-1}$ at
  $(n, a) = (0, 0)$ becomes $0 \cdot 0^{-1}$, which is indeterminate ($0/0$) in standard arithmetic
  and evaluates to $0 \neq 1$ in field arithmetic.
- **Lean counterexample**: `Papers.arxiv_2412_11222.counterexample_zero_zero` proves
  `(abParkingCount 0 0 1 : ℚ) = 1` while `((0 : ℚ) * ((0 : ℚ) + 1 * 0) ^ ((0 : ℤ) - 1)) = 0`.
- **Amended statements**:
  - `Papers.arxiv_2412_11222.abParkingCount_zero_left` establishes `abParkingCount 0 a b = 1` for
    all $a, b \in \mathbb{N}$, and `abParkingCount_zero_mid` establishes `abParkingCount n 0 b = 0`
    for all $n \ge 1$ and $b \in \mathbb{N}$.
  - `Papers.arxiv_2412_11222.abParkingCount_eq` establishes `abParkingCount n a b = a * (a + b * n) ^ (n - 1)`
    in `ℕ` for all $n \ge 1$ and $a, b \in \mathbb{N}$ (with `abParkingCount_eq_piecewise` covering
    all $n, a, b \in \mathbb{N}$), and `abParkingCount_eq_rat` / `abParkingCount_eq_real` establish
    the integer-exponent formula in `ℚ` and `ℝ` whenever `1 ≤ n ∨ 1 ≤ a`.

## Source & Attribution

- **Title**: *A Short Proof that the number of $(a,b)$-parking functions of length n $a(a+bn)^{n-1}$*
- **Author(s)**: AJ Bu, Doron Zeilberger
- **Copyright**: Copyright © 2024 AJ Bu, Doron Zeilberger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.11222 (`arXiv:2412.11222v2`, Dec. 20, 2024 source revision); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization is verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no `sorry`, custom axioms, or external oracle hypotheses.

Following Bu and Zeilberger's proof rather than circular-shift proofs on cyclic groups, we
formalize:

1. **$(a, b)$-Parking Functions and Classical Specialization**: Definition of $(a, b)$-parking
   functions of length $n$ as positive-integer tuples `x : Fin n → ℕ` whose nondecreasing
   rearrangement satisfies `(x ∘ Tuple.sort x) i ≤ a + i * b` (built directly on
   `Combinatorics.IsUParkingFunction` and `Combinatorics.uParkingFunctions`), prefix-count and
   monotone characterizations, concrete witnesses on `Fin 2` and `Fin 3`, and the explicit bijection
   `abParkingOneOneEquiv` to classical `(1, 1)`-parking functions.
2. **The $1$-Deletion / Shift Bijection and Recurrence**: Partition of $(a, b)$-parking functions
   by the number $r$ of entries equal to $1$, construction of the explicit bijection
   `oneDeletionEquiv` onto `Finset.powersetCard r Finset.univ × abParkingFunctions (n - r) (a + b * r - 1) b`
   for $1 \le a$ and $0 \le r \le n$, the resulting recurrence `abParkingCount_recurrence`,
   boundary evaluations at $n = 0$ and $a = 0$, and uniqueness `abParkingCount_unique`.
3. **Algebraic Binomial Recurrence and Closed-Form Enumeration**: Proof of Bu and Zeilberger's
   Footnote 1 binomial identity over arbitrary commutative rings (`abFormula_recurrence_ring`) and
   in `ℤ`, `ℚ`, and `ℝ`, followed by the inductive deduction of `abParkingCount n a b = a * (a + b * n) ^ (n - 1)`
   for $n \ge 1$ (`abParkingCount_eq`, `card_uParkingFunctions_ab`) as well as the piecewise
   formula (`abParkingCount_eq_piecewise`) and integer-exponent forms over `ℚ` and `ℝ` for
   $1 \le n \lor 1 \le a$ (`abParkingCount_eq_rat`, `abParkingCount_eq_real`).

Three boundary-condition discrepancies in the source preprint at degenerate parameter values
($a + bn - 1 = 0$, $a = 0$, and $(n, a) = (0, 0)$) are documented with compiling Lean
counterexamples and sharp amended statements in `## Formalization Notes`.

## Module Structure

| Source section / lines (`main.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Umbrella export | [`Papers/arxiv_2412_11222.lean`](Papers/arxiv_2412_11222/) | Re-exports all paper modules |
| Definition & `(1, 1)` specialization (lines 47–52) | [`OneDeletionBijection.lean`](Papers/arxiv_2412_11222/OneDeletionBijection.lean) | `abThreshold`, `IsABParkingFunction`, `abParkingFunctions`, `abParkingCount`, `abParkingOneOneEquiv` |
| $1$-Deletion bijection & recurrence (lines 58–65) | [`OneDeletionBijection.lean`](Papers/arxiv_2412_11222/OneDeletionBijection.lean) | `abParkingWithOnes`, `oneDeletionEquiv`, `card_abParkingWithOnes`, `abParkingCount_recurrence`, `abParkingCount_unique` |
| Binomial recurrence & closed form (lines 56, 67–75) | [`Enumeration.lean`](Papers/arxiv_2412_11222/Enumeration.lean) | `abFormula_recurrence_ring`, `abParkingCount_eq`, `card_uParkingFunctions_ab`, `abParkingCount_eq_rat`, `abParkingCount_eq_real` |
| Boundary counterexamples | [`Enumeration.lean`](Papers/arxiv_2412_11222/Enumeration.lean) | `counterexample_recurrence_sum_a1_b0`, `counterexample_bijection_a0`, `counterexample_p_recurrence_a0`, `counterexample_zero_zero` |
| Statement discrepancies | `## Formalization Notes` | Three boundary-condition notes with counterexamples and repairs |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system --require-oleans 'Papers.arxiv_2412_11222'
lake exe axioms --module 'Papers.arxiv_2412_11222'
```
