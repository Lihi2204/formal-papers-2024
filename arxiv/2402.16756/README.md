# Exact Jacobi Elliptic Solutions of the $abcd$-System

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jake Daniels and Nghiem V. Nguyen, *"Exact Jacobi elliptic solutions of the $abcd$-system"* (`arXiv:2402.16756`, submitted 2024-02-26), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two formula misprints identified in the compiled source `abcdsystem.tex` (`arXiv:2402.16756`) during formalization, together with their exact amended forms and Lean counterexamples.

### 1. Misprinted $w'$ coefficient in $\tilde{h}_{1,0}$ of equation `(3.9)`

- **Source location**: `abcdsystem.tex`, line 1000 (equation `(3.9)`).
- **Note**: In the $c = 0$, degree $n = 4$ algebraic system `(3.9)`, the final term of $\tilde{h}_{1,0}$ (arising from the linear $w'$ term in `(3.7)`) is printed as $+\sigma k_1^2 k_2$ instead of $+k_1$:
  $$\tilde{h}_{1,0} = 2 b \lambda^2 m^2 \sigma j_1 - 6 b \lambda^2 m^2 \sigma j_3 + 2 a \lambda^2 m^2 k_1 - b \lambda^2 \sigma j_1 + 6 b \lambda^2 \sigma j_3 - a \lambda^2 k_1 - \sigma j_1 + j_0 k_1 + j_1 k_0 + k_1.$$
  In the analogous $c \ne 0$ equation `(3.6)` (line 681), the same term is correctly printed as $+k_1$. Under the subsequent specialization $j_1 = j_3 = k_1 = 0$ used to form `(3.11)`, both expressions evaluate to $0$, so all downstream $c = 0$ derivations in Section 4.2 are unaffected.
- **Formalization**: `abcdCoeff1` in `Papers/arxiv_2402_16756/PolynomialReduction.lean` derives the coefficients directly from the traveling-wave ODE, giving $+k_1$ at $q = 0$.

### 2. Leading numerator factor in $j_0$ of equation `(4.3)`

- **Source location**: `abcdsystem.tex`, line 1255 (equation `(4.3)`).
- **Note**: In the $c = 0$ solution family `(4.3)` ($4b - d \ne 0$), the numerator of $j_0$ is printed as
  $$-32\,b\,\lambda^4\sigma^4(4b-d)^2(5b-3d)(11m^4 - 11m^2 - 4) + 3\sigma^2(4b-d)\big[3d - 4b\big(3 + 5a\lambda^2(2m^2-1)\big)\big] + 9a^2.$$
  Substituting $j_2$, $j_4$, $k_0$, and $k_2$ from `(4.3)` into the reduced equation $\bar{h}_{1,1} = 0$ in `(3.11)` (line 1039) uniquely determines $j_0$ and yields a leading coefficient of $-8$ rather than $-32$:
  $$j_0 = \frac{-8\,b\,\lambda^4\sigma^4(4b-d)^2(5b-3d)(11m^4 - 11m^2 - 4) + 3\sigma^2(4b-d)\big[3d - 4b\big(3 + 5a\lambda^2(2m^2-1)\big)\big] + 9a^2}{9\sigma^2(4b-d)^2}.$$
  In particular, at the solitary-wave limit $m = 1$, $11m^4 - 11m^2 - 4 = -4$, so $-8(11m^4 - 11m^2 - 4) = +32$.
- **Lean counterexample and amended theorem**:
  - `soln421_printed_counterexample` in `Papers/arxiv_2402_16756/CaseCZero.lean` evaluates the printed formula at the exact parameters of Figure 4.2.1(a) ($\lambda = 1/2$, $m = 1/2$, $\sigma = -2$, $a = 1$, $b = -1$, $c = 0$, $d = 1/3$, which satisfy `IsAbcdParams 1 (-1) 0 (1 / 3)` and all hypotheses of `(4.3)`), proving that `abcdCoeff1 ... 1 ≠ 0` and `¬ IsAbcdOdeSolution ...`.
  - `soln421J` and `soln421_isAbcdOdeSolution` (as well as `soln421_isAbcdPdeSolution` and `solitary421_isAbcdOdeSolution`) formalize the repaired solution with leading coefficient $-8$.

## Source & Attribution

- **Title**: *Exact Jacobi elliptic solutions of the $abcd$-system*
- **Author(s)**: Jake Daniels, Nghiem V. Nguyen
- **Copyright**: Copyright © 2024 Jake Daniels, Nghiem V. Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.16756 (`arXiv:2402.16756v2`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all sections of `abcdsystem.tex` (`arXiv:2402.16756`) unconditionally under standard Lean axioms:

1. **Boussinesq $abcd$-system and traveling-wave reduction (Section 1)**: Classical $C^3$ PDE formulation `IsAbcdPdeSolution`, dispersion parameter admissibility `IsAbcdParams`, all seven classical specializations (classical Boussinesq, Kaup, Bona–Smith, coupled BBM, coupled KdV, coupled KdV–BBM, and coupled BBM–KdV), and equivalence with the traveling-wave ODE system `IsAbcdOdeSolution` in $\xi = x - \sigma t$.
2. **Jacobi elliptic calculus (Section 2)**: First, second, and third derivatives of $u \mapsto \mathrm{cn}(\lambda u, m)^r$, smoothness, spatial periodicity with period $4K(m)/\lambda$ for $m \in (0, 1)$, degeneration to $\operatorname{sech}(\lambda\xi)$ at $m = 1$ and as $m \to 1^-$, and linear independence of powers of $\mathrm{cn}(\lambda\xi, m)$.
3. **Degree-truncation theorems (Section 3)**: Full proofs of Theorem 3.1 ($c \ne 0$: truncation at degree $2$ when $a^2 + b^2 \ne 0$, and semi-trivial truncation $\eta \equiv j_0$ when $a^2 + b^2 = 0$) and Theorem 3.2 ($c = 0$: truncation at degrees $(4, 2)$ when $b^2 + d^2 \ne 0$, and trivial constant solutions when $b^2 + d^2 = 0$ under `IsAbcdParams`), together with the exact algebraic coefficient systems at degrees $2$ and $4$.
4. **Exact cnoidal solution families (Section 4)**: Complete ODE and PDE verification, spatial periodicity, and concrete non-vacuity checks (at the parameter sets of Figures 4.1.1(a)–(b), 4.1.2(a)–(b), 4.2.1(a)–(b), and 4.2.2(a)–(b)) for all five solution families `(4.1.1)`, `(4.1.2)` (both sign branches), `(4.2.1)`, `(4.2.2)`, and the semi-trivial family `(4.3)`.
5. **Specializations, $c \to 0$ limit, and solitary-wave limits (Section 5)**: The $c \to 0$ limit taking the bottom-sign `(4.1.2)` family to `(4.2.2)` when $\sigma(b - 2d) > 0$ and $d \ne 0$, the three parameter specializations to `(4.3)`, the reduction to the Benjamin–Bona–Mahony equation at $\eta \equiv -1, a = 0$, and the exact $\operatorname{sech}$-solitary-wave profiles at $m = 1$ together with their $m \to 1^-$ limits.

Two minor typographical slips in display formulas of `abcdsystem.tex` (the $+k_1$ term in $\tilde{h}_{1,0}$ of equation `(3.9)` and the $-8$ vs. $-32$ leading numerator coefficient in $j_0$ of equation `(4.3)`) are documented with compiling Lean counterexamples and amended formulations in `## Formalization Notes`.

## Module Map

| Source Section | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section 1 & Section 2 | `Papers/arxiv_2402_16756/Preliminaries.lean` | `IsAbcdParams`, `IsAbcdPdeSolution`, `IsAbcdOdeSolution`, `isAbcdPdeSolution_travelingWave_iff`, `cnoidalEval`, `cnoidalEval_periodic`, `cnoidalEval_tendsto_solitary`, `hasDerivAt_jacobiCnExt_pow`, `hasDerivAt_deriv_jacobiCnExt_pow`, `hasDerivAt_deriv_deriv_jacobiCnExt_pow`, `eq_zero_of_sn_dn_mul_sum_jacobiCnExt_pow_eq_zero` |
| Section 3 (eqs. `(3.2)`, `(3.6)`, `(3.11)`) | `Papers/arxiv_2402_16756/PolynomialReduction.lean` | `quadCoeff`, `thirdDerivCoeff`, `abcdCoeff1`, `abcdCoeff2`, `isAbcdOdeSolution_cnoidalEval_iff`, `abcdCoeff1_two_*`, `abcdCoeff2_two_*`, `abcdCoeff1_four_even_*`, `abcdCoeff2_four_even_*` |
| Section 3 (Theorems 3.1 & 3.2) | `Papers/arxiv_2402_16756/Existence.lean` | `theorem1`, `theorem1_part1`, `theorem1_part2`, `theorem2`, `theorem2_part1`, `theorem2_part2`, `cnoidalEval_eta_const_of_c_ne_zero_of_sq_add_sq_eq_zero`, `cnoidalEval_const_of_c_eq_zero_of_sq_add_sq_eq_zero` |
| Section 4.1, Section 4.3 & Section 5 (BBM) | `Papers/arxiv_2402_16756/CaseCNonzero.lean` | `soln411J`, `soln411K`, `soln411Lam`, `soln411Sig`, `soln411_isAbcdOdeSolution`, `soln412J`, `soln412K`, `soln412_denom_iff`, `soln412_isAbcdOdeSolution`, `soln43J`, `soln43K`, `soln43_isAbcdOdeSolution`, `isAbcdPdeSolution_eta_neg_one_iff` |
| Section 4.2 | `Papers/arxiv_2402_16756/CaseCZero.lean` | `soln421J`, `soln421K`, `soln421_isAbcdOdeSolution`, `soln421_printed_counterexample`, `soln422J`, `soln422K`, `soln422_isAbcdOdeSolution`, `fig421a_valid`, `fig421b_valid`, `fig422a_valid`, `fig422b_valid` |
| Section 5 | `Papers/arxiv_2402_16756/LimitsAndSpecializations.lean` | `tendsto_soln412_bottom_c_zero`, `soln412_top_at_zero_eq_soln43`, `soln412_bottom_at_a_zero_eq_soln43`, `soln422_at_a_zero_eq_soln43`, `solitary412_isAbcdOdeSolution`, `solitary422_isAbcdOdeSolution`, `solitary421_isAbcdOdeSolution`, `solitary43_isAbcdOdeSolution`, `solitary411_isAbcdOdeSolution`, `tendsto_soln412_solitary` |
| Umbrella export | `Papers/arxiv_2402_16756.lean` | Re-exports all modules above |
