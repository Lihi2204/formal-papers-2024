# Integrals of Products of Legendre Polynomials with Logarithmic Weight (`arXiv:2404.11173`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Sebastian Schmutzhard-Höfler, *A simple derivation of the integrals of products of Legendre polynomials with logarithmic weight* (`arXiv:2404.11173`).

## Formalization Notes

Notes comparing `intloglegleg.tex` (`arXiv:2404.11173`) with its Lean 4 formalization in `Papers/arxiv_2404_11173/`.

### 1. Typographical Coefficient Slip in Intermediate Five-Point Recurrence (Equation (11), Section 2)

- **Source text**: In the derivation of the off-diagonal recurrence (`intloglegleg.tex`, Section 2, lines 268–274), the displayed intermediate identity Equation (11) is printed as
  $$(2n + 1) m N_{n,m} = (2m - 1)(n + 1) N_{n+1,m-1} + (2m - 1) n N_{n-1,m-1} - (2n + 1)(m + 1) N_{n,m-2}.$$
- **Note**: Multiplying Equation (9) by $(2n + 1)$ yields the trailing term $-(2n + 1)(m - 1) N_{n,m-2}$ (as written two lines earlier on line 264 and used in the subsequent substitution Equation (12) on line 287), rather than $-(2n + 1)(m + 1) N_{n,m-2}$. Whenever $n > m - 2 > 0$, we have $N_{n,m-2} = \frac{(-1)^{n+m-1}}{(n - m + 2)(n + m - 1)} \neq 0$, so the printed $(m + 1)$ coefficient differs from the true value by $2(2n + 1) N_{n,m-2} \neq 0$.
- **Compiling counterexample**: At $(n, m) = (3, 2)$ (which satisfies all standing assumptions $1 \le n$, $1 < m$, and $m < n$), the left-hand side $(2 \cdot 3 + 1) \cdot 2 \cdot N_{3,2}$ equals $\frac{7}{3}$ (`Papers.arxiv_2404_11173.mul_legendreLogProductIntegral_three_two_eq`), whereas the right-hand side with the printed $(m + 1)$ coefficient evaluates to $\frac{7}{6}$ (`Papers.arxiv_2404_11173.printed_recurrence_rhs_three_two_eq`), proved distinct in `Papers.arxiv_2404_11173.mul_legendreLogProductIntegral_three_two_ne_printed_rhs`.
- **Formalized statement**: We prove the corrected $(m - 1)$ identity in `Papers.arxiv_2404_11173.mul_legendreLogProductIntegral_recurrence`. Theorem 1 (`legendreLogProductIntegral_of_gt`) and Corollary 1 (`legendreLogProductIntegral_of_ne`) hold verbatim as stated in the paper.

### 2. Domain Scope of Diagonal Recurrence and Closed-Form Sum (Theorem 2, Section 2)

- **Formalization note**: In Section 2 (Theorem 2, lines 312–316), the diagonal recurrence $(2n + 1) N_{n,n} = (2n - 1) N_{n-1,n-1} - \frac{2}{(2n - 1) 2n (2n + 1)}$ and its closed-form sum $-1 - 2 \sum_{j=1}^n \frac{1}{(2j - 1) 2j (2j + 1)}$ are stated under the hypothesis $n > 1$ (following the explicit base cases $N_{0,0} = -1$ and $3 N_{1,1} = -\frac{4}{3}$), whereas in Section 1 (Equation (3), lines 139–140) they are displayed for $m = n$ without restricting to $n > 1$. In fact, the recurrence holds for all $n \ge 1$ (at $n = 1$, $3 N_{1,1} = -\frac{4}{3} = 1 \cdot N_{0,0} - \frac{2}{1 \cdot 2 \cdot 3}$) and the closed-form sum holds for all $n \in \mathbb{N}$ (with an empty sum at $n = 0$). We provide both the exact $n > 1$ statements (`mul_legendreLogProductIntegral_self_recurrence`, `mul_legendreLogProductIntegral_self_eq_sum_of_one_lt`) matching Theorem 2 verbatim and the general $n \ge 1$ / $n \in \mathbb{N}$ statements (`mul_legendreLogProductIntegral_self_recurrence_of_one_le`, `mul_legendreLogProductIntegral_self_eq_sum`).

## Source & Attribution

- **Title**: *A simple derivation of the integrals of products of Legendre polynomials with logarithmic weight*
- **Author(s)**: Sebastian Schmutzhard-Höfler
- **Copyright**: Copyright © 2024 Sebastian Schmutzhard-Höfler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.11173 (`arXiv:2404.11173v1`); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For $n, m \in \mathbb{N}$, define the logarithmic-weighted shifted Legendre product integral on $[0, 1]$ by

$$N_{n,m} := \int_0^1 P_n(2x - 1)\, P_m(2x - 1)\, \log(x)\, dx,$$

where $P_k$ denotes the classical Legendre polynomial (`Polynomial.legendre k`). Under standard Lean axioms, this formalization proves:

1. **Integrability, domain bridges, and symmetry**: Lebesgue interval integrability on `0..1` and Lebesgue set integrability on `Set.Ioo (0 : ℝ) 1` and `Set.Icc (0 : ℝ) 1`, agreement with the set integral over `(0, 1)` (where $x > 0$ so $\log x$ is strictly positive-domain), and index symmetry $N_{n,m} = N_{m,n}$.
2. **Blue's $m = 0$ formula and $m = 1$ base case**: $N_{n,0} = \frac{(-1)^{n+1}}{n(n+1)}$ for $n > 0$ (via `PaperLib.Analysis.OrthogonalPolynomials.LogarithmicMoments`) and $N_{n,1} = \frac{(-1)^{n+2}}{(n+2)(n-1)}$ for $n > 1$.
3. **Off-diagonal closed forms (Theorem 1 & Corollary 1)**:
   - For $n > m$: $N_{n,m} = \frac{(-1)^{n+m+1}}{(n - m)(n + m + 1)}$.
   - For $n \neq m$: $N_{n,m} = \frac{(-1)^{n+m+1}}{|n - m|(n + m + 1)}$.
4. **Diagonal recurrence and closed-form sum (Theorem 2)**:
   - $N_{0,0} = -1$ and $3 N_{1,1} = -\frac{4}{3}$ ($N_{1,1} = -\frac{4}{9}$).
   - For $n > 1$ (and extended to all $n \ge 1$):
     $$(2n + 1) N_{n,n} = (2n - 1) N_{n-1,n-1} - \frac{2}{(2n - 1) 2n (2n + 1)}.$$
   - For $n > 1$ (and extended to all $n \in \mathbb{N}$):
     $$(2n + 1) N_{n,n} = -1 - 2 \sum_{j = 1}^n \frac{1}{(2j - 1) 2j (2j + 1)}.$$

## Module Structure

All declarations for this paper live inside `namespace Papers.arxiv_2404_11173`:

- `Papers/arxiv_2404_11173.lean`: Root module re-exporting `OffDiagonal` and `Diagonal`.
- `Papers/arxiv_2404_11173/OffDiagonal.lean`: Definition of `legendreLogProductIntegral`, integrability and domain bridges, shifted Bonnet three-term recurrences, base cases $m = 0, 1$, the repaired five-point off-diagonal recurrence, Theorem 1 (`legendreLogProductIntegral_of_gt`), Corollary 1 (`legendreLogProductIntegral_of_ne`), concrete off-diagonal evaluations, a counterexample to the misprinted $(m + 1)$ coefficient in Equation (11), and a diagonal sharpness witness at $(0, 0)$.
- `Papers/arxiv_2404_11173/Diagonal.lean`: Degree-one base evaluation (`three_mul_legendreLogProductIntegral_one_one`), shifted Bonnet reduction and three-term diagonal identity, Theorem 2 recurrence (`mul_legendreLogProductIntegral_self_recurrence`) and closed-form sum (`mul_legendreLogProductIntegral_self_eq_sum_of_one_lt` and `mul_legendreLogProductIntegral_self_eq_sum`), concrete diagonal evaluations at $n = 2, 3$, and a sharpness witness at $(1, 1)$.
- `PaperLib/Analysis/OrthogonalPolynomials/LogarithmicMoments.lean`: Reusable background theory of logarithmic integrability, monomial and polynomial logarithmic moments on $[0, b]$ and $[0, 1]$, adjacent Legendre derivative factorizations, shifted Legendre harmonic kernel integrals, and Blue's (1979) shifted Legendre logarithmic integral.
