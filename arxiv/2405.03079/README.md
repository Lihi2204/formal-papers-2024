# Explicit Expressions for Moments of the Area Under Dyck and Motzkin Paths (`arXiv:2405.03079v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Explicit Expressions for the First 20 Moments of the Area Under Dyck and Motzkin Paths* by AJ Bu, Shalosh B. Ekhad, and Doron Zeilberger (`arXiv:2405.03079v1`).

## Formalization Notes

- **Title**: *Explicit Expressions for the First 20 Moments of the Area Under Dyck and Motzkin Paths*
- **Author(s)**: AJ Bu, Shalosh B. Ekhad, and Doron Zeilberger
- **Source**: https://arxiv.org/abs/2405.03079 (`arXiv:2405.03079v1`, `main.tex`)

### Note

#### 1. Inline Factorial Formula for the Motzkin Numbers (`main.tex`, Fact 2, line 98)

- **Compiled source statement** (`arXiv:2405.03079v1`, `main.tex`, line 98):
  > Also let $M_n$ be the Motzkin numbers $\sum_{r=0}^{n} \frac{n! (2r)!}{r!^2 (r+1)! (n-r)!}$ (same as $M_0(n)$).

- **Mathematical note**:
  Since $\frac{n!}{r!(n-r)!} = \binom{n}{r}$ and $\frac{(2r)!}{r!(r+1)!} = C_r$, the printed sum evaluates to $\sum_{r=0}^n \binom{n}{r} C_r$ rather than the Motzkin number $M_n = M_0(n) = \sum_{r=0}^{\lfloor n/2 \rfloor} \binom{n}{2r} C_r$. In a Motzkin excursion of length $n$ with $r$ up-steps, there must also be $r$ down-steps and $n - 2r$ horizontal steps, so choosing the positions of the $2r$ non-horizontal steps contributes $\binom{n}{2r} = \frac{n!}{(2r)!(n-2r)!}$ rather than $\binom{n}{r} = \frac{n!}{r!(n-r)!}$. At $n = 1$, there is a single Motzkin path from $(0, 0)$ to $(1, 0)$ (one horizontal step), so $M_1 = M_0(1) = 1$, whereas the printed sum evaluates to $\binom{1}{0} C_0 + \binom{1}{1} C_1 = 1 + 1 = 2$; more generally, the printed sum strictly exceeds $M_0(n)$ for every $n \ge 1$. All closed-form formulas for $M_1(n), \dots, M_4(n)$ in the paper use the standard Motzkin numbers $M_n = M_0(n)$.

- **Formalized counterexample and amended identity** (`Papers/arxiv_2405_03079/Defs.lean`, under standard Lean axioms):
  - Counterexample at $n = 1$ and strict inequality for all $n \ge 1$:
    `Papers.arxiv_2405_03079.motzkin_binomial_catalan_sum_at_one`,
    `Papers.arxiv_2405_03079.motzkin_binomial_catalan_sum_gt`, and
    `Papers.arxiv_2405_03079.motzkin_binomial_catalan_sum_ne`.
  - Repaired factorial-sum identity $M_0(n) = M_n = \sum_{r=0}^{\lfloor n/2 \rfloor} \frac{n!}{r!(r+1)!(n-2r)!}$:
    `Papers.arxiv_2405_03079.motzkinAreaPowerSum_zero` and
    `Papers.arxiv_2405_03079.motzkinAreaPowerSum_zero_cast_eq_sum_factorial_div`.

## Source & Attribution

- **Title**: *Explicit Expressions for the First 20 Moments of the Area Under Dyck and Motzkin Paths*
- **Author(s)**: AJ Bu, Shalosh B. Ekhad, and Doron Zeilberger
- **Copyright**: Copyright © 2024 AJ Bu, Shalosh B. Ekhad, and Doron Zeilberger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.03079 (`arXiv:2405.03079v1`, `main.tex`); arXiv `math.CO` (May 5, 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2405_03079.lean` and `Papers/arxiv_2405_03079/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in `Papers.arxiv_2405_03079` (and its reusable lattice-path foundations in `PaperLib/Combinatorics/LatticePath/ExcursionArea.lean` and `PaperLib/Combinatorics/LatticePath/Asymptotics.lean`) are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero conditional conjecture hypotheses:

- **Canonical lattice-path carriers**: Dyck excursions (`Combinatorics.DyckPath (2 * n) 0 0`) and Motzkin excursions (`Combinatorics.MotzkinPath n 0 0`), together with their equivalences to zero-sum prefix-nonnegative step sequences in $\{-1, 1\}^{2n}$ and $\{-1, 0, 1\}^n$, `DyckWord` equivalence, trapezoidal area identity $\sum_{t=0}^{p-1} \frac{y_t + y_{t+1}}{2} = \sum_{t=0}^p y_t$, and first-return decompositions (`PaperLib/Combinatorics/LatticePath/ExcursionArea.lean`).
- **Fact 1 and Fact 2 for all $r \in \mathbb{N}$**: Polynomial-exponential representations
  $$C_r(n) = P_1(n) C_n + P_2(n) 4^n \qquad\text{and}\qquad M_r(n) = Q_1(n) M_n + Q_2(n) M_{n+1} + Q_3(n) 3^n + Q_4(n) (-1)^n$$
  with $P_1, P_2, Q_1, Q_2, Q_3, Q_4 \in \mathbb{Q}[X]$ proved for every $r \in \mathbb{N}$ (`exists_poly_dyckAreaPowerSum`, `exists_poly_motzkinAreaPowerSum`).
- **All explicit closed-form expressions printed in `main.tex`**: Exact rational formulas for $C_1(n), C_2(n), C_3(n), C_4(n), C_5(n)$ (`main.tex`, lines 135–160) and $M_1(n), M_2(n), M_3(n), M_4(n)$ (`main.tex`, lines 173–205). The external Maple script `qEWplus.txt` and external text output tables `oqEWplus1.txt` ($C_6 \dots C_{20}$) and `oqEWplus2.txt` ($M_5 \dots M_{20}$) referenced by external URLs in `main.tex` are not included in the source archive.
- **Convergence to Janson's Brownian excursion area moments for all $r \in \mathbb{N}$**: Following `main.tex` (lines 118–127, citing Equations (6)–(7) of Janson `[J]`), `brownianExcursionMoment k` formalizes $\frac{4\sqrt{\pi} 2^{-k/2} k!}{\Gamma((3k-1)/2)} K_k$ via Janson's rational recurrence `jansonK`, and the raw, central, and centralized-scaled moments of random Dyck and Motzkin excursion areas are proved to converge as $n \to \infty$ to the corresponding Brownian excursion area moments for **every** order $r \in \mathbb{N}$ (and in particular for the first twenty moments $0 \le r \le 20$).

## Module Map

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2405_03079.lean` | Top-level umbrella re-exporting all modules in `Papers.arxiv_2405_03079`. |
| `Papers/arxiv_2405_03079/Defs.lean` | Area power sums `dyckAreaPowerSum` and `motzkinAreaPowerSum`, base cases, factorial representations, line-98 discrepancy counterexamples, first-return recurrences, raw/central/scaled moments, variance positivity for $n \ge 2$, `jansonK`, and `brownianExcursionMoment` / `CentralMoment` / `ScaledCentralMoment`. |
| `Papers/arxiv_2405_03079/DyckMoments.lean` | Proof of Fact 1 (`exists_poly_dyckAreaPowerSum`) for all $r \in \mathbb{N}$ and explicit closed-form formulas for $C_1(n), \dots, C_5(n)$. |
| `Papers/arxiv_2405_03079/MotzkinMoments.lean` | Explicit closed-form formulas for $M_1(n), \dots, M_4(n)$. |
| `Papers/arxiv_2405_03079/MotzkinStructure.lean` | Proof of Fact 2 (`exists_poly_motzkinAreaPowerSum`) for all $r \in \mathbb{N}$. |
| `Papers/arxiv_2405_03079/DyckAsymptotics.lean` | Singular generating-function expansion in $(1 - 4X)^{-m/2}$ and raw scaled Dyck area moment limit `tendsto_dyckRawMoment_div_rpow` for all $r \in \mathbb{N}$. |
| `Papers/arxiv_2405_03079/MotzkinAsymptotics.lean` | Singular generating-function expansion in $(1 - 3X)^{-a/2}(1 + X)^{-b/2}$, Darboux convolution transfer, and raw scaled Motzkin area moment limit `tendsto_motzkinRawMoment_div_rpow` for all $r \in \mathbb{N}$. |
| `Papers/arxiv_2405_03079/BrownianExcursionLimit.lean` | Central and centralized-scaled moment limits (`tendsto_dyckCentralMoment_div_rpow`, `tendsto_motzkinCentralMoment_div_rpow`, `tendsto_dyckScaledCentralMoment`, `tendsto_motzkinScaledCentralMoment`, `Fin 21` specializations), asymptotic coincidence of Dyck and Motzkin scaled moments, and exact third Brownian excursion area moments and skewness. |
| `## Formalization Notes` | Formalization note on the inline factorial sum for $M_n$ on line 98 of `main.tex`, with compiling counterexamples and amended identity. |

## Formalization Notes Note

See `## Formalization Notes` for the statement discrepancy in the inline factorial sum for $M_n$ on line 98 of `main.tex` (`arXiv:2405.03079v1`), which evaluates to $\sum_{r=0}^n \binom{n}{r} C_r$ rather than $M_n = \sum_{r=0}^{\lfloor n/2 \rfloor} \binom{n}{2r} C_r = \sum_{r=0}^{\lfloor n/2 \rfloor} \frac{n!}{r!(r+1)!(n-2r)!}$, together with the formalized counterexamples (`motzkin_binomial_catalan_sum_at_one`, `motzkin_binomial_catalan_sum_gt`, `motzkin_binomial_catalan_sum_ne`) and amended identity (`motzkinAreaPowerSum_zero_cast_eq_sum_factorial_div`).
