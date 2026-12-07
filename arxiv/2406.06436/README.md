# Formalization of `arXiv:2406.06436v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Mihai Prunescu, *"On other two representations of the C-recursive integer sequences by terms in modular arithmetic"* (`arXiv:2406.06436v1`, 2024-06-10).

## Source & Attribution

- **Title**: *On other two representations of the C-recursive integer sequences by terms in modular arithmetic*
- **Author(s)**: Mihai Prunescu
- **Copyright**: Copyright © 2024 Mihai Prunescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.06436 (`arXiv:2406.06436v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations reside inside `namespace Papers.arxiv_2406_06436` and are exported via `Papers/arxiv-2406.06436.lean`.
- Every compiled definition, lemma, theorem, proposition, corollary, and concrete example from `main.tex` (`arXiv:2406.06436v1`) is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only, with zero `sorry`s and zero custom axioms.
- Five source claims (two general lemmas and three groups of explicit Section 9 example index bounds) fail under the literally stated source hypotheses/bounds; for each, the formalization proves both an explicit counterexample theorem under the source assumptions and the sharp repaired theorem (see [Formalization Notes](#formalization-notes)).

## Canonical Upstream Carriers Used

- `PaperLib.Algebra.LinearRecurrence.Basic` (`LinearRecurrence.IsCFinite`, `LinearRecurrence.exists_not_isCFinite_int`): linked to `IsHomogRecurrence` and `IsCRecursive` in `Basic.lean` and `Decomposition.lean`.
- `Mathlib.Data.Nat.Fib.Basic` (`Nat.fib`), `PaperLib.Algebra.LinearRecurrence.Lucas` (`lucasU`, `lucasV`), `PaperLib.Data.Nat.Zeckendorf` (`Nat.lucas`), and `PaperLib.NumberTheory.FibonacciPolynomial.Lucas` (`Nat.pell`, `Nat.pellLucas`): used and bridged in `ExamplesDeg2Neg.lean`.
- `Mathlib.NumberTheory.Pell` (`Pell.Solution₁`, `Pell.IsFundamental`): used in `Pell.lean` and `ExamplesDeg2PosPell.lean`.
- `PaperLib.NumberTheory.Real.SupergoldenRatio` (`LinearRecurrence.narayanaRec`): used and bridged in `ExamplesDeg3.lean` (with `tribonacciSeq` and `tribonacciRec` defined locally in `ExamplesDeg3.lean`).

## Module Map

- `Papers/arxiv-2406.06436.lean` — Top-level umbrella importing all 15 submodules.
- `Papers/arxiv-2406.06436/Basic.lean` — Section 1–2 definitions (`IsHomogRecurrence`, `IsCRecursiveDeg`, `IsCRecursive`, `recurrencePoly`, `revPrefixPoly`) and `LinearRecurrence` equivalence.
- `Papers/arxiv-2406.06436/Decomposition.lean` — Section 2 (`decomposition`, `remPoly`, `numPoly`): polynomial identity `B(X) S_k(X) = C_k(X) + X^(k+1) A(X)`, uniqueness, degree/coefficient structure, and modular evaluation identities.
- `Papers/arxiv-2406.06436/GrowthBounds.lean` — Section 3 (`Lemman/s`, repaired `Lemman/3` with `counterexample_lemman3_at_zero`, `Lemmacoeffinequalities`): asymptotic exponential bounds on `|s(n)|` and `C_k(X)` coefficients.
- `Papers/arxiv-2406.06436/GenMonicPoly.lean` — Section 3 (`GenMonicPoly`, `LemmaGeneralizedPolynomials`): generalized monic polynomials and asymptotic dominance.
- `Papers/arxiv-2406.06436/ModularExtraction.lean` — Shared remainder–quotient (`modDiv_eq_of_bounds`, `floor_modDiv_eq_of_bounds`) and remainder–remainder (`modMod_eq_of_bounds`, `real_modMod_eq_of_bounds`) extraction lemmas.
- `Papers/arxiv-2406.06436/Representations.lean` — Sections 4–5 (`Theoremmoddivrep`, `Theoremmodmodrep`): general remainder–quotient and remainder–remainder representations for degree `d ≥ 2` sequences over `ℕ`.
- `Papers/arxiv-2406.06436/IntegerSequences.lean` — Section 6 (`Lemmarecurrencesumisprod` with `counterexample_sum_rule_noncomm` and commuting/commutative repairs, `TheoremIntegers`, `Cormoddivforint`, `Cormodmodforint`).
- `Papers/arxiv-2406.06436/LowDegreeDeg2.lean` — Sections 7.1 & 7.3: general, correction-free (`α₂ < 0`), and shifted integer degree-`2` modular formulas.
- `Papers/arxiv-2406.06436/LowDegreeDeg3.lean` — Section 7.2: general and correction-free (`α₂ ≤ 0`, `α₃ < 0`) degree-`3` modular formulas.
- `Papers/arxiv-2406.06436/Pell.lean` — Section 8: C-recursive theory and general modular representations for Pell equation solutions `X^2 - kY^2 = 1`.
- `Papers/arxiv-2406.06436/ExamplesDeg2Neg.lean` — Section 9.1: Fibonacci, Lucas, Pell, and Pell–Lucas numbers.
- `Papers/arxiv-2406.06436/ExamplesDeg2Pos.lean` — Section 9.2: nonnegative integers, all-twos sequence, Mersenne numbers `2^n - 1`, and `2^n + 1`, with counterexamples and sharp repairs.
- `Papers/arxiv-2406.06436/ExamplesDeg2PosPell.lean` — Section 9.2: Pell equation `X^2 - 7Y^2 = 1` with `b = 256`, counterexamples, and sharp necessary-and-sufficient (`iff`) index characterizations.
- `Papers/arxiv-2406.06436/ExamplesDeg2Int.lean` — Section 9.3: generalized Gaussian Fibonacci integers (`OEIS A088137`, with `n = 2` counterexample and repair) and `OEIS A002249`.
- `Papers/arxiv-2406.06436/ExamplesDeg3.lean` — Section 9.4: Tribonacci, Padovan, and Narayana's cows sequences.

## Formalization Notes

This file documents mathematical discrepancies identified during the formalization of Mihai Prunescu, *"On other two representations of the C-recursive integer sequences by terms in modular arithmetic"* (`arXiv:2406.06436v1`, `main.tex`). Each item is proved under standard Lean axioms in `namespace Papers.arxiv_2406_06436`, with both a formal counterexample and a sharp repaired theorem.

### Mathematical Discrepancies (Counterexamples and Sharp Repairs)

1. **`Lemman/3` (`main.tex:136-138`, `arXiv:2406.06436v1`) — fails at `n = 0`**
   - **Source statement**: Claims that for every C-recursive sequence $s \in \mathbb{C}^{\mathbb{N}}$, there exists $b \geq 1$ such that $|s(n)| < b^{n/3}$ for all $n \geq 0$.
   - **Issue**: At $n = 0$, $b^{0/3} = 1$, so the strict inequality $|s(0)| < 1$ fails whenever $|s(0)| \geq 1$.
   - **Formal refutation & repair** (`GrowthBounds.lean`): `Papers.arxiv_2406_06436.counterexample_lemman3_at_zero` refutes the `n = 0` bound on the constant C-recursive sequence `s ≡ 1`; `Papers.arxiv_2406_06436.exists_norm_lt_rpow_div_three` proves the repaired bound for all `n ≥ 1`.

2. **`Lemmarecurrencesumisprod` (`main.tex:282-292`, `arXiv:2406.06436v1`) — requires commutativity of coefficients**
   - **Source statement**: States over an arbitrary ring $R$ that if $\sum_{a=0}^d \alpha_a s(n+a) = 0$ and $\sum_{b=0}^g \beta_b t(n+b) = 0$, and $B_{s+t}(X) = B_s(X) B_t(X) = \sum_{i=0}^{d+g} \gamma_i X^i$, then $\sum_{i=0}^{d+g} \gamma_i (s(n+i) + t(n+i)) = 0$.
   - **Issue**: The proof (`main.tex:297-299`) reverses the order of multiplication $\alpha_a \beta_b = \beta_b \alpha_a$, which does not hold in general over a noncommutative ring $R$.
   - **Formal refutation & repair** (`IntegerSequences.lean`): `Papers.arxiv_2406_06436.counterexample_sum_rule_noncomm` constructs an explicit counterexample over `Matrix (Fin 2) (Fin 2) ℤ` with `d = g = 1` and all recurrence coefficients nonzero. `Papers.arxiv_2406_06436.sum_prodRuleCoeffs_add_eq_zero_of_commute` proves the identity under `∀ a b, Commute (α a) (β b)`, and `Papers.arxiv_2406_06436.sum_prodRuleCoeffs_add_eq_zero` specializes it to any `[CommRing R]`.

3. **Section 9.2 remainder–remainder index bounds (`main.tex:520-543`, `arXiv:2406.06436v1`)**
   - **`PropFormulaNaturals` (`main.tex:521-523`)**: Claims the $b = 2$ remainder–remainder formula for $s(n) = n$ for all $n \geq 2$. It fails at $n = 2$ (evaluating to $3 \neq 2$) and $n = 4$ (evaluating to $5 \neq 4$).
     - **Refutation & sharp repair** (`ExamplesDeg2Pos.lean`): `Papers.arxiv_2406_06436.counterexample_nat_modMod_two_at_two`, `Papers.arxiv_2406_06436.counterexample_nat_modMod_two_at_four`, and `Papers.arxiv_2406_06436.nat_modMod_two` (valid for `n = 3 ∨ 5 ≤ n`).
   - **`PropFormulaMersenne` (`main.tex:535-537`)**: Claims the $b = 4$ remainder–remainder formula for Mersenne numbers $2^n - 1$ for all $n \geq 2$. It fails for every even $n \geq 2$, evaluating to $2^n \neq 2^n - 1$.
     - **Refutation & sharp repair** (`ExamplesDeg2Pos.lean`): `Papers.arxiv_2406_06436.counterexample_mersenne_modMod_four_even`, `Papers.arxiv_2406_06436.real_counterexample_mersenne_modMod_four_even`, and the sharp odd repair `Papers.arxiv_2406_06436.mersenne_modMod_four_odd` (`real_mersenne_modMod_four_odd`) for odd `n ≥ 2`.
   - **Sequence `2^n + 1` (`main.tex:541-543`, `OEIS A000051`)**: Claims the $b = 7$ remainder–remainder formula for all $n \geq 1$. It fails at $n = 2$, where it evaluates to $6 \neq 5$.
     - **Refutation & sharp repair** (`ExamplesDeg2Pos.lean`): `Papers.arxiv_2406_06436.counterexample_twoPowAddOne_modMod_seven_at_two`, `Papers.arxiv_2406_06436.real_counterexample_twoPowAddOne_modMod_seven_at_two`, and `Papers.arxiv_2406_06436.twoPowAddOne_modMod_seven` (`real_twoPowAddOne_modMod_seven`) for `n = 1 ∨ 3 ≤ n`.

4. **Section 9.2 Pell's equation `X^2 - 7Y^2 = 1`, `b = 256` (`main.tex:550-559`, `arXiv:2406.06436v1`)**
   - **Source statement**: Claims all four $b = 256$ formulas for $(x(n), y(n))$ (`OEIS A001081`, `A001080`) hold for all $n \geq 0$.
   - **Issues & sharp `iff` characterizations** (`ExamplesDeg2PosPell.lean`):
     - `x(n)` remainder–quotient (`main.tex:551`): fails at `n = 0` (`8 ≠ 1`, `Papers.arxiv_2406_06436.counterexample_pellSevenX_modDiv_at_zero`, `floor_counterexample_pellSevenX_modDiv_at_zero`); holds iff `1 ≤ n` (`pellSevenX_modDiv_twoFiveSix`, `pellSevenX_modDiv_twoFiveSix_iff`).
     - `y(n)` remainder–quotient (`main.tex:555`): fails at `n = 0` (`4 ≠ 0`, `Papers.arxiv_2406_06436.counterexample_pellSevenY_modDiv_at_zero`, `floor_counterexample_pellSevenY_modDiv_at_zero`); holds iff `1 ≤ n` (`pellSevenY_modDiv_twoFiveSix`, `pellSevenY_modDiv_twoFiveSix_iff`).
     - `x(n)` remainder–remainder (`main.tex:553`): fails at `n = 0` (`0 ≠ 1`, `counterexample_pellSevenX_modMod_at_zero`) and at every even `2 ≤ n ≤ 528`, where it evaluates to `x(n) + 1 ≠ x(n)` (`counterexample_pellSevenX_modMod_even`, `counterexample_pellSevenX_modMod_at_two`, `counterexample_pellSevenX_modMod_at_four`); holds iff `n % 2 = 1 ∨ 530 ≤ n` (`pellSevenX_modMod_twoFiveSix`, `real_pellSevenX_modMod_twoFiveSix`, `pellSevenX_modMod_twoFiveSix_iff`).
     - `y(n)` remainder–remainder (`main.tex:557`): holds at `n = 0`, fails at every even `2 ≤ n ≤ 280`, where it evaluates to `y(n) + 1 ≠ y(n)` (`counterexample_pellSevenY_modMod_even`, `counterexample_pellSevenY_modMod_at_two`, `counterexample_pellSevenY_modMod_at_four`); holds iff `n = 0 ∨ n % 2 = 1 ∨ 282 ≤ n` (`pellSevenY_modMod_twoFiveSix`, `real_pellSevenY_modMod_twoFiveSix`, `pellSevenY_modMod_twoFiveSix_iff`).

5. **Section 9.3 Generalized Gaussian Fibonacci integers `OEIS A088137` (`main.tex:572-576`, `arXiv:2406.06436v1`)**
   - **Source statement**: Claims the $b = 32$ remainder–quotient formula for $t(n) = s(n) + 3^{n+1}$ (and $s(n) = t(n) - 3^{n+1}$) holds for all $n \geq 1$.
   - **Issue**: Fails at $n = 2$, where the expression evaluates to $28 \neq 29 = t(2)$ (and $1 \neq 2 = s(2)$), because $32^1 = 32 < 9 t(1) - 9 t(0) = 63$.
   - **Formal refutation & repair** (`ExamplesDeg2Int.lean`): `Papers.arxiv_2406_06436.counterexample_genGaussFibShift_modDiv_at_two` proves the `n = 2` refutation; `genGaussFibShift_modDiv_thirtyTwo` through `floor_genGaussFib_modDiv_thirtyTwo` prove the formula for `n = 1 ∨ 3 ≤ n`.

### Minor Typographical Notes in `main.tex` (`arXiv:2406.06436v1`)

These typographical slips in `main.tex` do not affect the intended statements formalized in Lean:

- `main.tex:140`: Proof of `Lemman/3` prints $b^{s/3}$ instead of $b^{n/3}$.
- `main.tex:195,208-225`: Proof of `Theoremmoddivrep` prints $X^{n(d-2)}$ where $b^{n(d-2)}$ is intended (and `main.tex:203,253` write $h(Y)$).
- `main.tex:288`: Statement of `Lemmarecurrencesumisprod` prints $\alpha_{d-1} X^{d+n-1}$ instead of $\alpha_{d-1} X^{d-1}$.
- `main.tex:370,425`: Prose prints "quotient -- quotient" where "remainder -- remainder" is intended.
- `main.tex:445`: Prints $B_t(X) = X^3 + \beta_1 X^2 + \beta_2 X + \beta_3 X$ instead of constant term $\beta_3$.
- `main.tex:448`: Prints $t(2) = s(2) + c^3 = -\alpha_1 s(1) - \alpha_2 s(2) + c^3$ instead of $-\alpha_1 s(1) - \alpha_2 s(0) + c^3$.
- `main.tex:462` vs. `main.tex:467`: Line 462 prints $(x(0), y(0)) = (0, 1)$, whereas line 467 and $(x(1) \pm y(1)\sqrt{k})^0 = 1$ give $x(0) = 1, y(0) = 0$.
- `main.tex:470`: Prints $A(x)$ for $A(X)$.
- `main.tex:575`: Prints `128^{2n + \lfloor n/2` (missing `\rfloor}`) and `9 128^n` (missing `\cdot`).
