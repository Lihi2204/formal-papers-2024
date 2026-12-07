# Formalization of *The number of $k$-potent elements in the quaternion algebra $\mathbb{H}_{\mathbb{Z}_p}$* (`arXiv:2412.02652v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement and arithmetic discrepancies encountered while formalizing Cristina Flaut and Andreea Baias, *"The number of $k$-potent elements in the quaternion algebra $\mathbb{H}_{\mathbb{Z}_p}$"*, `arXiv:2412.02652v1` (`main.tex`). Every item below applies to compiled statements under the paper's standing assumption that $p$ is an odd prime, and is accompanied by a compiling Lean verification on `ℍ[ZMod p]` and the corresponding amended statement.

---

### 1. Inclusive vs. Nonzero Zero Divisors in Proposition 2(i)

- **Source location**: `arXiv:2412.02652v1`, Section 1, lines 154–164 (`Proposition 2 i)`) and lines 198–201 (`Remark 6`).
- **Note**: Line 155 glosses the number of zero divisors in $\mathbb{H}_{\mathbb{Z}_p}$ as *"the number of nonzero elements $x \in \mathbb{H}_{\mathbb{Z}_p}$ such that $\mathbf{n}(x) = 0$"*, whereas Proposition 2(i) quotes the count $p^3 + p^2 - p$ from C. J. Miguel and R. Serôdio (`[MS; 11]`, Theorem 2.1). In `[MS; 11]`, $0$ is included in the zero-divisor set $\{x \in \mathbb{H}_{\mathbb{Z}_p} : \mathbf{n}(x) = 0\}$ (matching Remark 6 on line 200, which subtracts the $p^2$ nilpotent elements—including $0$—from $p^3 + p^2 - p$ to obtain $p^3 - p$). Restricting to *nonzero* elements with $\mathbf{n}(x) = 0$ yields $p^3 + p^2 - p - 1$ rather than $p^3 + p^2 - p$ (for $p = 3$, $32 \neq 33$).
- **Lean witness & amended statements** (`Papers/arxiv-2412.02652/Preliminaries.lean`):
  - `Quaternion.card_ne_zero_and_normSq_eq_zero_three`: proves that for the odd prime $p = 3$, `{x : ℍ[ZMod 3] | x ≠ 0 ∧ Quaternion.normSq x = 0}` has cardinality $32 \neq 3^3 + 3^2 - 3$.
  - `Quaternion.card_not_mem_nonZeroDivisors` and `Quaternion.card_normSq_eq_zero`: prove the inclusive count `Nat.card {x : ℍ[ZMod p] // x ∉ nonZeroDivisors ℍ[ZMod p]} = p ^ 3 + p ^ 2 - p` for all odd primes $p$.
  - `Quaternion.card_ne_zero_and_normSq_eq_zero` and `Quaternion.card_ne_zero_and_not_mem_nonZeroDivisors`: prove the nonzero zero-divisor count $p^3 + p^2 - p - 1$ for all odd primes $p$.

---

### 2. Nilpotency Index of $0$ in Remark 3

- **Source location**: `arXiv:2412.02652v1`, Section 1, lines 171–174 (`Remark 3`).
- **Note**: Remark 3 states that a nilpotent element $x \in \mathbb{H}_{\mathbb{Z}_p}$ has nilpotency index $2$ and $\mathbf{n}(x) = \mathbf{t}(x) = 0$. While $x^2 = 0 \iff \mathbf{n}(x) = \mathbf{t}(x) = 0$ holds for every $x$ (including $x = 0$, consistent with the total nilpotent count $p^2$ in Proposition 4), the zero quaternion satisfies $0^1 = 0$ and thus has nilpotency index $1$ rather than $2$.
- **Lean witness & amended statements** (`Papers/arxiv_2412_02652/Defs.lean`):
  - `Quaternion.isNilpotent_iff_normSq_and_reducedTrace` and `Quaternion.isNilpotent_iff_sq_eq_zero`: prove $x^2 = 0 \iff \mathbf{n}(x) = \mathbf{t}(x) = 0$ for all $x \in \mathbb{H}[\mathbb{Z}/p\mathbb{Z}]$.
  - `Quaternion.nilpotencyIndex_eq_two_of_ne_zero`: proves `nilpotencyIndex x = 2` under the hypothesis `x ≠ 0`.

---

### 3. Indexing Alignment of $\Theta_p(k)$ in Remark 13

- **Source location**: `arXiv:2412.02652v1`, Section 2, lines 303–310 (`Remark 13`), compared with Sections 3–6 (lines 375, 612, 799, 949, 960, 972).
- **Note**: In Section 2, the count of elements of multiplicative order $2$ in $\mathbb{Z}_p^\times$ is written $\Theta_p(2)$, whereas Sections 3–6 uniformly define $\Theta_p(k)$ as the number of elements of order $k - 1$ in $\mathbb{Z}_p^\times$ (writing $\Theta_3(3)$ for order-$2$ units in Example 23(i)). Following the uniform convention of Sections 3–6, `ZMod.thetaCount p k` counts units of order $k - 1$ in `(ZMod p)ˣ`.
- **Lean statement** (`Papers/arxiv_2412_02652/Defs.lean`):
  - `ZMod.thetaCount_three`: proves `ZMod.thetaCount p 3 = 1` for every odd prime $p$.

---

### 4. Nonzero Hypotheses in Remark 15

- **Source location**: `arXiv:2412.02652v1`, Section 3, lines 435–439 (`Remark 15`).
- **Note**: Remark 15 states that $3a^2$ and $3b^2$ are simultaneously quadratic residues or non-residues in $\mathbb{Z}_p$. This equivalence requires $a \neq 0$ and $b \neq 0$ (for example, at $p = 5$, $3 \cdot 0^2 = 0$ is a square while $3 \cdot 1^2 = 3$ is not); downstream in Section 3, the remark is applied only to traces satisfying $\mathbf{t}_x^3 = -1$, which are automatically nonzero.
- **Lean statements** (`Papers/arxiv_2412_02652/LowPotent.lean`):
  - `ZMod.isSquare_three_mul_sq_iff_isSquare_three` and `ZMod.isSquare_three_mul_sq_iff`: include `ha : a ≠ 0` and `hb : b ≠ 0`.

---

### 5. Boundary Case $p = 3$ in Proposition 16 and Theorem 17

- **Source location**: `arXiv:2412.02652v1`, Section 3, lines 445–466 (`Proposition 16` and `Theorem 17`, equation (5)), compared with lines 473–485 (`Example 18 i)`).
- **Note**: Under the standing assumption that $p$ is an odd prime, Section 3 defines $\mathfrak{N}_4$ via Propositions 9 and 11 according to whether $3\mathbf{t}_x^2$ is a square in $\mathbb{Z}_p$, and states in Proposition 16 and Theorem 17 that the non-scalar subcase has $\Upsilon_p(4)\mathfrak{N}_4$ elements and $\mathcal{I}_p(4) = \Theta_p(4)(p^2 + p + 1) + \Upsilon_p(4)\mathfrak{N}_4$. At $p = 3$, $3\mathbf{t}_x^2 = 0$ in $\mathbb{Z}_3$ ($\Upsilon_3(4) = 1$ with $\mathbf{t}_x = 2 \equiv -1$, $\Theta_3(4) = 0$):
  1. Propositions 9 and 11 require $g \neq 0$, whereas $x_1^2 + x_2^2 + x_3^2 = 0$ in $\mathbb{Z}_3$ has $3^2 = 9$ solutions by Proposition 5 rather than $2\mathcal{N}_0 + (3 - 2)(3 + 1) = 6$ (when $0 = 0^2$ is counted as a square) or $3(3 + 1) = 12$ (the non-square branch).
  2. Among those $9$ solutions, $(x_1, x_2, x_3) = (0, 0, 0)$ yields the scalar quaternion $x = 2^{-1}\mathbf{t}_x = 1 \in \mathbb{H}_{\mathbb{Z}_3}$, which satisfies $x^3 = 1$, $\mathbf{t}_1 = -1$, and $\mathbf{n}_1 = 1 = \mathbf{t}_1^2$ modulo $3$, but is $2$-potent (idempotent) rather than $4$-potent.

  Excluding $(0, 0, 0)$ leaves $\mathcal{I}_3(4) = 3^2 - 1 = 8$, which agrees with the direct hand calculation in Example 18(i) on line 485 while differing from the symbolic value $6$ given by equation (5) at $p = 3$. For all odd primes $p \neq 3$, $3\mathbf{t}_x^2 \neq 0$ and $(0, 0, 0)$ is not a solution, so Proposition 16 and Theorem 17 hold as stated.
- **Lean witnesses & amended statements** (`Papers/arxiv-2412.02652/LowPotent.lean`):
  - `Quaternion.prop16_three_counterexample` and `Quaternion.thm17_three_counterexample`: verify on `ℍ[ZMod 3]` (`Nat.Prime 3`, `Odd 3`) that the actual counts are $8$, while `ZMod.upsilonFour 3 * ZMod.nFour 3 = 6` (and the non-square branch gives $12$).
  - `Quaternion.card_isKPotent_four_of_normSq_eq_sq_reducedTrace` and `Quaternion.kPotentCount_four_of_ne_three`: prove Proposition 16 and Theorem 17 for all odd primes $p$ with `p ≠ 3`.
  - `Quaternion.kPotentCount_four`: proves the unified formula `if p = 3 then 8 else ZMod.thetaCount p 4 * (p ^ 2 + p + 1) + ZMod.upsilonFour p * ZMod.nFour p` across all odd primes $p$.

---

### 6. Arithmetic Evaluation at $p = 29$ in Example 20(vii)

- **Source location**: `arXiv:2412.02652v1`, Section 4, lines 777–779 (`Example 20 vii)`). (Note also minor typographical slips in Section 4: line 685 refers to $\Theta_p(5)$ as the number of "$4$-potent elements" rather than "$5$-potent elements", and displayed equation (6) on line 704 writes $(2x_1)^2 + (2x_2) + (2x_3) = \mathbf{t}_x^2$ for $(2x_1)^2 + (2x_2)^2 + (2x_3)^2 = \mathbf{t}_x^2$; neither affects Theorem 19.)
- **Note**: Example 20(vii) reports $\mathcal{I}_{29}(5) = 4872$. For the odd prime $p = 29 \equiv 1 \pmod 4$, $(\mathbb{Z}_{29})^\times$ has $\Theta_{29}(5) = 2$ elements of multiplicative order $4$ ($\{12, 17\}$), $t^4 \equiv -4 \equiv 25 \pmod{29}$ has $\Upsilon_{29}(5) = 4$ solutions ($\{11, 13, 16, 18\}$), and $\mathfrak{N}_5 = 2(2 \cdot 29 - 1) + 27 \cdot 28 = 870$. Both Definition 1 and Theorem 19 therefore yield
  $$\mathcal{I}_{29}(5) = 2(29^2 + 29 + 1) + (4 + 1) \cdot 870 = 1742 + 4350 = 6092 \neq 4872.$$
- **Lean witness & amended statement** (`Papers/arxiv-2412.02652/FivePotent.lean`):
  - `Quaternion.kPotentCount_five_twentyNine`: proves `Quaternion.kPotentCount 29 5 = 6092 ∧ Quaternion.kPotentCount 29 5 ≠ 4872`.

---

### 7. Scalar Summand, Minimal-Order Filtering, and $k \ge 4$ Restriction in Theorem 21

- **Source location**: `arXiv:2412.02652v1`, Section 5, lines 849–906 (`Theorem 21`, equations (8)–(10)).
- **Note**: Three adjustments are needed in the general $k$-potent counting formula $\mathcal{I}_p(k) = \Theta_p(k)\,p(p + 1) + \Psi_{k-1} + \mathcal{N}_{k-1}$ (equation (10), line 904):
  1. **Domain restriction $k \ge 4$**: The Cayley–Hamilton reduction of $x^{k-1}$ to $A_2 x^2 + B_1 x + C = 0$ (equation (8) and its step-down to $A_2, B_1$) requires $k \ge 4$, whereas $k = 2$ and $k = 3$ are handled separately by Proposition 2(ii) (`Quaternion.kPotentCount_two`) and Theorem 14 (`Quaternion.kPotentCount_three`).
  2. **Omitted $+\Theta_p(k)$ scalar summand**: In Case 2(ii), line 877 identifies the $\Theta_p(k)$ scalar $k$-potent elements $x \in \mathbb{Z}_p^\times$ of multiplicative order $k - 1$ (from $A_2\mathbf{t}_x + B_1 \neq 0$). Whereas Theorems 14, 17, and 19 combine Case 1 ($\Theta_p(k)\,p(p + 1)$) with these $\Theta_p(k)$ scalars to form $\Theta_p(k)(p^2 + p + 1)$, lines 899 and 904 retain only $\Theta_p(k)\,p(p + 1)$. For $(p, k) = (7, 4)$, $\Theta_7(4) = 2$, $\Psi_3 = 0$, and equation (9) has $168$ solutions, so equation (10) gives $2 \cdot 56 + 0 + 168 = 280$, whereas $\mathcal{I}_7(4) = 282$.
  3. **Minimal-exponent non-scalar restriction in equation (9)**: The polynomial system $A_2\mathbf{t}_x + B_1 = 0$, $A_2\mathbf{n}_x + 1 = 0$ leading to equation (9) characterizes quaternions with $\mathbf{t}_x \neq 0$, $\mathbf{n}_x \neq 0$, and vanishing linear coefficient in $x^{k-1} = 1$. Without restricting to non-scalar solutions for which $k$ is the *smallest* integer $> 1$ with $x^k = x$, raw solutions of equation (9) (`Quaternion.eqNineRawCount`) also include the scalar $x = 1$ whenever $p \mid (k - 1)$ (e.g., $(p, k) = (3, 4)$ gives $9$ raw solutions vs. $8$ non-scalar $4$-potent elements) and non-scalar elements whose multiplicative order properly divides $k - 1$ when $k - 1$ is composite (e.g., $(p, k) = (7, 7)$ gives $672$ raw solutions—including the $168$ non-scalar $4$-potent elements—vs. $504$ non-scalar $7$-potent elements). (Note also minor intermediate typographical slips on lines 854, 866, 876, and 880: writing $C = 1$ and $+C$ whose signs cancel in $A_2\mathbf{n}_x + 1 = 0$, printing $B_{k-3}$ for $B_{k-4}$, and writing $A_2^{k-1} = 1$ for $A_2^{k-1} = (-1)^{k-1}$.)
- **Lean witnesses & amended statements** (`Papers/arxiv-2412.02652/GeneralPotent.lean`):
  - `Quaternion.thm21_missing_scalar_counterexample`: proves at $(p, k) = (7, 4)$ that `ZMod.thetaCount 7 4 * (7 * (7 + 1)) + ZMod.psiCount 7 4 + Quaternion.eqNineRawCount 7 4 = 280` (with `eqNineMinCount 7 4 = 168 = eqNineRawCount 7 4`), while `Quaternion.kPotentCount 7 4 = 282`.
  - `Quaternion.thm21_raw_eqNine_three_four_counterexample` and `Quaternion.thm21_raw_eqNine_seven_seven_counterexample`: prove `eqNineRawCount 3 4 = 9 ∧ eqNineMinCount 3 4 = 8` and `eqNineRawCount 7 7 = 672 ∧ eqNineMinCount 7 7 = 504`.
  - `Quaternion.kPotentCount_eq_general`: proves $\mathcal{I}_p(k) = \Theta_p(k)(p^2 + p + 1) + \Psi_{k-1} + \mathcal{N}_{k-1}^{\mathrm{min}}$ unconditionally for every odd prime $p$ and every $k \ge 4$.
  - `Quaternion.kPotentCount_eq_of_prime_sub_one`: proves that whenever $k \ge 4$, $k - 1$ is prime, and $k - 1 \neq p$, `eqNineMinCount p k = eqNineRawCount p k` and $\mathcal{I}_p(k) = \Theta_p(k)(p^2 + p + 1) + \Psi_{k-1} + \mathcal{N}_{k-1}^{\mathrm{raw}}$.

---

### 8. Exact-Order Clarification for $\mathcal{S}_{d_j}$ in Section 6

- **Source location**: `arXiv:2412.02652v1`, Section 6, lines 939–962 (`Theorem 22`, equation (14)).
- **Note**: Lines 939–942 informally state that the solutions of $x^{d_j} = 1$ are $(d_j + 1)$-potent elements of nonzero norm and denote their count by $\mathcal{S}_{d_j}$. Because $x^{d_j} = 1$ is also satisfied by elements whose multiplicative order properly divides $d_j$ (such as $x = 1$), the disjoint partition $\mathcal{N}_p(k) = \mathcal{S}_1 + \sum_{j=1}^r \mathcal{S}_{d_j}$ and the identity $\mathcal{S}_{d_j} = \mathcal{I}_p(d_j + 1) - \Theta_p(d_j + 1)\,p(p + 1)$ on lines 946–950 (confirmed by Example 23(i)–(iii)) use $\mathcal{S}_d$ as the count of units of *exact* multiplicative order $d$ (`Quaternion.exactOrderQuatCount p d`), so Theorem 22 holds verbatim.
- **Lean statements** (`Papers/arxiv-2412.02652/UnitRoots.lean`):
  - `Quaternion.exactOrderQuatCount_eq_sub`: proves $\mathcal{S}_d = \mathcal{I}_p(d + 1) - \Theta_p(d + 1)\,p(p + 1)$ for units of exact multiplicative order $d \ge 2$.
  - `Quaternion.unitRootCount_eq_one_add_sum_divisors` and `Quaternion.coe_int_unitRootCount_eq`: prove Theorem 22 in `ℕ` and `ℤ` for all odd primes $p$ and $k > 0$.

## Source & Attribution

- **Title**: *The number of $k$-potent elements in the quaternion algebra $\mathbb{H}_{\mathbb{Z}_p}$*
- **Authors**: Cristina Flaut and Andreea Baias
- **Source**: https://arxiv.org/abs/2412.02652 (`arXiv:2412.02652v1`, submitted 3 December 2024)
- **Copyright**: Copyright © 2024 Cristina Flaut and Andreea Baias (retained under the source license).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, canonical URL: https://creativecommons.org/licenses/by/4.0/, full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0 (Disclaimer of Warranties and Limitation of Liability), the source work is licensed "as-is" and "as-available", without warranties or conditions of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2412.02652.lean` and `Papers/arxiv-2412.02652/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source arXiv preprint `arXiv:2412.02652v1`.
- **Non-Endorsement**: Nothing in this formalization constitutes or implies permission to assert or imply that Cristina Flaut, Andreea Baias, or any licensor endorses this adaptation or its use.

## Mathematical Overview & Formalization Scope

This directory formalizes every definition, proposition, remark, theorem, and numerical example across Sections 1–6 (together with the concluding computational benchmark values) of `arXiv:2412.02652v1` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or unproven assumptions. All declarations live strictly inside `namespace Papers.arxiv_2412_02652`.

For an odd prime $p$, the quaternion algebra $\mathbb{H}_{\mathbb{Z}_p} = \left(\frac{-1,-1}{\mathbb{Z}_p}\right)$ is modeled directly by Mathlib's Hamilton quaternion algebra `ℍ[ZMod p]` (`Quaternion (ZMod p) = QuaternionAlgebra (ZMod p) (-1) 0 (-1)`), equipped with conjugation `star`, norm `Quaternion.normSq`, and linear reduced trace `QuaternionAlgebra.reducedTrace (-1) 0 (-1)`. An element $x$ in a ring is **$k$-potent** (`IsKPotent k x`) if $k > 1$ is the smallest integer greater than $1$ satisfying $x^k = x$ (recovering `IsIdempotentElem x` at $k = 2$).

Four statement or arithmetic discrepancies in `arXiv:2412.02652v1` are documented with compiling Lean witnesses and sharp amended theorems in `## Formalization Notes`:
1. **Proposition 2(i) vs. line 155** (Section 1): inclusive zero-divisor convention $p^3 + p^2 - p$ (`x ∉ nonZeroDivisors ℍ[ZMod p]`) vs. nonzero zero divisors $p^3 + p^2 - p - 1$ ($32 \neq 33$ at $p = 3$).
2. **Proposition 16 & Theorem 17 at $p = 3$** (Section 3): at $p = 3$, $3\mathbf{t}_x^2 = 0$ vanishes in $\mathbb{Z}_3$ and admits the scalar idempotent $x = 1$, so the symbolic formula evaluates to $6$ whereas $\mathcal{I}_3(4) = 8$ (as computed directly in Example 18(i)); proved under `p ≠ 3` alongside the unified all-odd-prime formula `Quaternion.kPotentCount_four`.
3. **Example 20(vii) at $p = 29$** (Section 4): $\mathcal{I}_{29}(5) = 6092$ rather than $4872$.
4. **Theorem 21, equation (10)** (Section 5): restoring the $+\Theta_p(k)$ scalar $k$-potent summand from line 877 ($\Theta_p(k)(p^2 + p + 1)$ rather than $\Theta_p(k)\,p(p + 1)$) and restricting equation (9) solutions to non-scalar elements of minimal exponent $k$ (`Quaternion.eqNineMinCount`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2412.02652v1`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 1 (Algebraic setup, Definition 1, Remark 3, Remark 13) | `Papers/arxiv-2412.02652/Defs.lean` | Basis multiplication table, quadratic Cayley–Hamilton identity, matrix splitting `ℍ[ZMod p] ≃ₐ[ZMod p] Matrix (Fin 2) (Fin 2) (ZMod p)`, `nilpotencyIndex`, `IsKPotent`, `ZMod.thetaCount`, `Quaternion.kPotentCount`, nilpotent and zero/nonzero-norm $k$-potency characterizations |
| Section 1 (Propositions 5, 8, 9, 10, 11 & Remark 12) | `Papers/arxiv-2412.02652/SumSquares.lean` | Binary and ternary sum-of-squares fiber counts over `ZMod p` in both `ℕ` and `ℝ` (via `Real.sin ((p : ℝ) * Real.pi / 2)`) |
| Section 1 (Propositions 2, 4, 7 & Remark 6) | `Papers/arxiv-2412.02652/Preliminaries.lean` | Counts of nilpotents ($p^2$), fixed-trace zero-norm slices $A_x, B_y$ ($p(p + 1)$), zero-norm nonzero-trace quaternions ($p^3 - p$), zero divisors ($p^3 + p^2 - p$ inclusive, $p^3 + p^2 - p - 1$ nonzero), idempotents ($p^2 + p + 2$), and Case 1 zero-norm $k$-potent count $\Theta_p(k)\,p(p + 1)$ |
| Sections 2 & 3 (Theorem 14, Remark 15, Proposition 16, Theorem 17, Example 18) | `Papers/arxiv-2412.02652/LowPotent.lean` | $\mathcal{I}_p(3) = 2p^2 + 2p + 1$, explicit $4$-potent count $\mathcal{I}_p(4)$ for $p \neq 3$ and unified formula across all odd primes $p$, $p = 3$ boundary analysis, and evaluations for $p \in \{3, 5, 7, 11, 13, 17, 19, 23, 29\}$ |
| Section 4 (Theorem 19 & Example 20) | `Papers/arxiv-2412.02652/FivePotent.lean` | Unconditional explicit $5$-potent count $\mathcal{I}_p(5) = \Theta_p(5)(p^2 + p + 1) + (\Upsilon_p(5) + 1)\mathfrak{N}_5$ for all odd primes $p$, plus evaluations for $p \in \{3, 5, 7, 11, 13, 17, 19, 23, 29\}$ |
| Section 5 (Theorem 21) | `Papers/arxiv-2412.02652/GeneralPotent.lean` | Pure $k$-potent norm set $S_{k-1}$ and uniform quadratic character, $\Psi_{k-1}$, recursive power-reduction coefficients $(A_j, B_{j-1})$, equation (9), separation witnesses, and general counting formulas `Quaternion.kPotentCount_eq_general` and `Quaternion.kPotentCount_eq_of_prime_sub_one` |
| Section 6 (Theorem 22 & Example 23) | `Papers/arxiv-2412.02652/UnitRoots.lean` | Divisor-sum count $\mathcal{N}_p(k) = 1 + \sum_{d \mid k, d > 1} (\mathcal{I}_p(d + 1) - \Theta_p(d + 1)\,p(p + 1))$ of roots of $x^k = 1$ in `ℍ[ZMod p]`, and evaluations $\mathcal{N}_3(4) = 20$, $\mathcal{N}_3(6) = 30$, $\mathcal{N}_5(4) = 184$ |

## Main Formalized Theorems

- **Section 1 Preliminaries**:
  - `Quaternion.card_not_mem_nonZeroDivisors` / `Quaternion.card_ne_zero_and_normSq_eq_zero`: inclusive ($p^3 + p^2 - p$) and nonzero ($p^3 + p^2 - p - 1$) zero-divisor counts in `ℍ[ZMod p]`.
  - `Quaternion.card_isIdempotentElem` / `Quaternion.kPotentCount_two`: `ℍ[ZMod p]` has $p^2 + p + 2$ idempotent elements.
  - `Quaternion.card_isNilpotent`: `ℍ[ZMod p]` has $p^2$ nilpotent elements (`ZMod.card_three_sq_eq_zero` proves $x_1^2 + x_2^2 + x_3^2 = 0$ has $p^2$ solutions in `ZMod p`).
  - `Quaternion.card_zeroNormSameTraceSet_eq`: every nonzero-trace slice $A_x = \{w \in \mathbb{H}_{\mathbb{Z}_p} : \mathbf{n}_w = 0,\ \mathbf{t}_w = \mathbf{t}_x\}$ has cardinality $p(p + 1)$.
  - `ZMod.card_sq_add_sq_eq_real_of_ne_zero`, `ZMod.card_sq_add_sq_eq_zero`, `ZMod.card_three_sq_eq_real_of_not_isSquare`, `ZMod.card_three_sq_eq_real_of_isSquare`: binary and ternary sum-of-squares solution counts over `ZMod p`.
- **Section 2 ($k = 3$)**:
  - `Quaternion.kPotentCount_three`: $\mathcal{I}_p(3) = 2p^2 + 2p + 1$ for every odd prime $p$.
- **Section 3 ($k = 4$)**:
  - `Quaternion.kPotentCount_four_of_ne_three`: for every odd prime $p \neq 3$, $\mathcal{I}_p(4) = \Theta_p(4)(p^2 + p + 1) + \Upsilon_p(4)\mathfrak{N}_4$ (extended to all odd primes $p$ in `Quaternion.kPotentCount_four`).
- **Section 4 ($k = 5$)**:
  - `Quaternion.kPotentCount_five`: for every odd prime $p$, $\mathcal{I}_p(5) = \Theta_p(5)(p^2 + p + 1) + (\Upsilon_p(5) + 1)\mathfrak{N}_5$.
- **Section 5 (General $k \ge 4$)**:
  - `Quaternion.kPotentCount_eq_general`: $\mathcal{I}_p(k) = \Theta_p(k)(p^2 + p + 1) + \Psi_{k-1} + \mathcal{N}_{k-1}^{\mathrm{min}}$ for all odd primes $p$ and all $k \ge 4$, coinciding with `Quaternion.eqNineRawCount` whenever $k - 1$ is prime and $k - 1 \neq p$ (`Quaternion.kPotentCount_eq_of_prime_sub_one`).
- **Section 6 (Solutions of $x^k = 1$)**:
  - `Quaternion.unitRootCount_eq_one_add_sum_divisors`: for every odd prime $p$ and positive integer $k > 0$, $\mathcal{N}_p(k) = 1 + \sum_{d \in k.\mathrm{divisors} \setminus \{1\}} \bigl(\mathcal{I}_p(d + 1) - \Theta_p(d + 1)\,p(p + 1)\bigr)$.
