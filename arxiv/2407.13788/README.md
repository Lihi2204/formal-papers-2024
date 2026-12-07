# New Borwein-Type Conjectures (`arXiv:2407.13788`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Modulus-7 Borwein Conjecture at $n = 2, 3$ (Conjecture 1.5, Section 1, lines 139–154)

#### Source Statement
In `main.tex` (Section 1, Conjecture 1.5, lines 139–154), the paper states for positive integers $n$:
\[
  P_{n,7}(q):= \frac{(q;q)_{7n}}{(q^7;q^7)_n} = \sum_{m=0}^{21n^2} d_m(n) q^m,
\]
and asserts that
\[
  d_{7m}(n) \ge 0 \quad\text{and}\quad d_{7m+1}(n),\, d_{7m+3}(n),\, d_{7m+4}(n),\, d_{7m+6}(n) \le 0
  \quad\text{for all } m \text{ and } n.
\]

#### Note
The universal nonpositivity assertion for $d_{7m+1}(n)$ and $d_{7m+6}(n)$ over all positive integers $n \ge 1$ does not hold at $n = 2$ or $n = 3$:
- At $n = 2$ ($\deg P_{2,7} = 84$): $d_{41}(2) = d_{7 \cdot 5 + 6}(2) = 1 > 0$ and $d_{43}(2) = d_{7 \cdot 6 + 1}(2) = 1 > 0$.
- At $n = 3$ ($\deg P_{3,7} = 189$): $d_{55}(3) = d_{7 \cdot 7 + 6}(3) = 1 > 0$ and $d_{134}(3) = d_{7 \cdot 19 + 1}(3) = 1 > 0$.

The sign pattern does hold at $n = 1$ (with $d_{7m+5}(1)$ changing sign after $m = 0$).

#### Lean Counterexamples and Amended Statement
- **Counterexamples**:
  - `QSeries.coeff_borweinPoly_two_seven_43`, `QSeries.coeff_borweinPoly_two_seven_41`, `QSeries.not_modSevenSignPatternAt_two`, and `QSeries.not_modSevenBorweinConjectureUnrestricted` (`PaperLib/NumberTheory/QSeries/BorweinConjectures.lean`).
  - `Papers.arxiv_2407_13788.coeff_borweinPoly_three_seven_55`, `Papers.arxiv_2407_13788.coeff_borweinPoly_three_seven_134`, and `Papers.arxiv_2407_13788.not_modSevenSignPatternAt_three` (`Papers/arxiv_2407_13788/Computations.lean`).
- **Base case**: `QSeries.modSevenSignPatternAt_one` proves the sign pattern at $n = 1$.
- **Formalized statement**: `QSeries.ModSevenBorweinConjecture` restricts the universal claim to $n \ge 4$ (`∀ n : ℕ, 4 ≤ n → QSeries.ModSevenSignPatternAt n`; bridged in `Papers.arxiv_2407_13788.modSevenBorweinConjecture_iff_repaired`).

### 2. Subscript Omission in Conjecture 1.3 (Section 1, line 111)

In line 109 of `main.tex`, Conjecture 1.3 introduces $\nu_n(q)$, $\phi_n(q)$, $\chi_n(q)$, $\psi_n(q)$, and $\omega_n(q)$, while the displayed equation on line 111 prints $\psi(q^5)$ and $\omega(q^5)$ without the subscript $n$. The formalizations `QSeries.ThirdBorweinConjecture` and `Papers.arxiv_2407_13788.thirdBorweinConjecture_iff_prod` consistently retain the index $n$ on all five polynomials.

## Source & Attribution

- **Title**: *New Borwein-type conjectures*
- **Author(s)**: Alexander Berkovich, Aritram Dhar
- **Copyright**: Copyright © 2025 Alexander Berkovich, Aritram Dhar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.13788 (`arXiv:2407.13788v3`); DOI: https://doi.org/10.1080/10586458.2025.2471935; *Experimental Mathematics* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Boundary

- **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only; zero custom axioms and zero `sorry`.

1. **Proved under standard Lean axioms**:
   - Arithmetic-progression polynomial $m$-multisection, signed $m$-multisection, reconstruction, uniqueness, and reciprocal duality (`PaperLib.Algebra.Polynomial.Multisection`).
   - Borwein quotient polynomials $P_{n,k}(q) = \frac{(q;q)_{kn}}{(q^k;q^k)_n} = \prod_{j=1}^{k-1} (q^j; q^k)_n$, rational-function and scalar quotient identities, degree formulas, fixed-degree palindromicity for odd $k$ (and even $(k - 1)n$), and Andrews's three-term recurrences (`PaperLib.NumberTheory.QSeries.BorweinPoly`, `Papers.arxiv_2407_13788.andrews_recurrence_A`–`C`).
   - Product-form equivalences and conditional deductions for Section 1 and Section 3 Item 4 (`firstBorweinHypothesis_iff_prod`, `firstBorwein_prod`, `firstBorwein_prod_unique`, `wangKrattenthalerSecondBorweinHypothesis_iff_prod`, `thirdBorweinConjecture_iff_prod`, `cubicBorweinConjecture_iff_prod`, `wangKrattenthalerCubicZeroMultisectHypothesis_iff_prod`, `problemSection3Item4_of_conjectures`, `problemSection3Item4_of_cubicBorweinConjecture`).
   - All Section 2 multisection decompositions and duality identities `(2.1)–(2.7)` (`polyX`–`polyZ`, `polyA`–`polyE`), together with the threshold-reversal deductions of Remarks 1 and 2 (`Duality`, `ModFiveDuality`, `Computations`).
   - Exact Section 3 polynomial computations:
     - Low-degree (`0..13`) and dual high-degree (`1076..1089`) terms of $X_{11,9}(q)$, proving `¬ (polyX ℤ 11 9).HasNonnegCoeffs`.
     - Complete 32-term expansion of $B_{2,4}(q)$ (`polyB_two_four_eq`), proving multiple sign changes in both $B_{2,4}(q)$ and $E_{2,4}(q)$.
   - Exact small-$n$ verifications of Conjectures 1.1–1.4 (`n ≤ 3` unconditionally for First in `firstBorwein_prod_of_le_three`; `n ≤ 2` for Second, Third, and Cubic), Conjecture 1.5 (`n = 0, 1`), Conjecture 2.1 (`n ∈ {1, 2}` for `i ∈ {4, 5, 6, 7, 8}`), and Conjecture 2.2 (`n ∈ {1, 2}` for `i ∈ {2, 3}`).
   - Kernel-verified Maple checks at `n = 65` (`conjecture21Maple65`, `conjecture21At_four_65` verifying $\alpha^{(4)}(65)\cdot 65^2 = 3170$; `conjecture22Maple65`, `conjecture22At_two_65` verifying $\tilde\beta^{(2)}(65)\cdot 65^2 = 4274$ together with $\tilde\alpha^{(2)}(65)\cdot 65^2 = 4790$; and strict sign-change witnesses at `m = 3170 / 3171`, `4790 / 4791`, and `4274 / 4275` in `conjecture21At_four_65_verified` and `conjecture22At_two_65_verified`), executed on degree-`50700` `(borweinPoly ℤ 65 3) ^ 4` and degree-`84500` `(borweinPoly ℤ 65 5) ^ 2` via base-$2^{576}$ Kronecker packing, palindromicity, and SWAR sign checking (`PackedPoly`, `Maple65Checks`, `Conjectures`).
   - Explicit counterexamples at `n = 2` and `n = 3` refuting the unrestricted $1 \le n$ form of Conjecture 1.5 (`QSeries.not_modSevenSignPatternAt_two`, `QSeries.not_modSevenBorweinConjectureUnrestricted`, `Papers.arxiv_2407_13788.not_modSevenSignPatternAt_three`).

2. **Formulated as `Prop` predicates (external published results / open conjectures)**:
   - External published theorem passed as an explicit `Prop` hypothesis under standard Lean axioms: First Borwein (`Papers.arxiv_2407_13788.FirstBorweinHypothesis`, proved analytically by C. Wang, *Adv. Math.* **394** (2022), 108028), used explicitly in `firstBorwein_prod`, `firstBorwein_prod_unique`, `problemSection3Item4_of_conjectures`, and `problemSection3Item4_of_cubicBorweinConjecture` (while `n ≤ 3` is proved unconditionally in `firstBorwein_prod_of_le_three`).
   - Open conjectures: Third Borwein (`QSeries.ThirdBorweinConjecture`), Cubic Borwein (`QSeries.CubicBorweinConjecture`), repaired $n \ge 4$ Modulus-7 Borwein (`QSeries.ModSevenBorweinConjecture`), Conjecture 2.1 (`Conjecture21`, including empirical $n \to \infty$ threshold interval limits in Table 1), Conjecture 2.2 (`Conjecture22`, including empirical $n \to \infty$ threshold interval limits in Table 2), and Section 3 Item 4 (`ProblemSection3Item4`).
   - Unrefereed preprint hypotheses from Wang and Krattenthaler (`arXiv:2201.12415`, `[KW22]`): Second Borwein (`QSeries.WangKrattenthalerSecondBorweinHypothesis`), Cubic $0 \bmod 3$ nonnegativity (`QSeries.WangKrattenthalerCubicZeroMultisectHypothesis`), and Modulus-5 $0 \bmod 5$ nonnegativity (`QSeries.WangKrattenthalerModFiveNonnegHypothesis`), passed explicitly as `Prop` hypotheses where assumed.

## Module Map

| Module | Contents & Paper Correspondence |
|:--- |:--- |
| `PaperLib.Algebra.Polynomial.Multisection` | Polynomial $m$-multisection, signed multisection, reconstruction, uniqueness, reciprocal duality |
| `PaperLib.NumberTheory.QSeries.BorweinPoly` | $P_{n,k}(q)$, $q$-Pochhammer quotient identities, degrees, palindromicity, Andrews's recurrences |
| `PaperLib.NumberTheory.QSeries.BorweinConjectures` | Single sign-change threshold API, preprint hypotheses, Conjectures 1.3–1.5, small-$n$ checks, `n = 2` refutation |
| `Papers.arxiv_2407_13788.Duality` | Modulo-3 equations `(2.1)–(2.3)` and Remark 1 (`polyX`–`polyZ`), threshold duality |
| `Papers.arxiv_2407_13788.ModFiveDuality` | Modulo-5 equations `(2.4)–(2.7)` and Remark 2 (`polyA`–`polyE`), threshold duality |
| `Papers.arxiv_2407_13788.PackedPoly` | Verified base-$2^B$ Kronecker-packed polynomial arithmetic and balanced product tree |
| `Papers.arxiv_2407_13788.Maple65Checks` | SWAR sign-bit verifier and kernel-verified `n = 65` checks (`checkConjecture21At65`, `checkConjecture22At65`) |
| `Papers.arxiv_2407_13788.Conjectures` | Section 1 theorems and bridges, Andrews's recurrences (`n ≥ 1`), Conjectures 2.1–2.2, proved `n = 65` Maple checks, Remark 3, Section 3 Item 4 |
| `Papers.arxiv_2407_13788.Computations` | Remarks 1–2 on Conjectures 2.1–2.2, truncated evaluator, $X_{11,9}$, $B_{2,4}$, `n = 3` mod-7 witness |
| `Papers.arxiv_2407_13788.SmallChecks` | Unconditional small-$n$ verifications of Conjectures 2.1 and 2.2 (`n = 1, 2`) |
| `Papers.arxiv_2407_13788` | Top-level paper module re-exporting all paper modules |
